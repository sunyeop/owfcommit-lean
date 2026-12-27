import OwfCommit.Circuits.GateLists.Boolean
import OwfCommit.Machines.WordAlgorithms.Fields

/-!
# Generating all NAND circuits from the input length

A direct generator receives just `1^n` and emits one string describing
every wire of every output circuit. In particular it gets neither the
input value nor any output advice. We show that this single-generator
convention and the indexed convention agree. Reading a wire back uses
the length headers and two scans through framed words.
-/
namespace OwfCommit.CircuitBoolean

open StackProgramCode (Word)
open StackProgramUnary (ones)
open StackProgramCompose (Outputs)
open UniformWordMachine (Machine)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair)
open WordAlgorithmLoop (Range)
open WordAlgorithmTable (table Given)
open WordAlgorithmFrame (leading leading_pack)
open WordAlgorithmFields (fields fields_eq)
open GateArithmeticTable (room index)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (iteWord natLt)

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev Net := (v : ℕ) × CircuitNP.Circuit v

namespace Net

def gate (C : Net) (j : Fin (C.1+1)) : Message :=
  pack (C.2.left j).val (pack (C.2.right j).val [C.2.nand j,C.2.constant j])

def encode (C : Net) : Message :=
  pack C.1 (pack C.2.width (fields C.gate))

def eval (C : Net) (w : Message) : Bool :=
  CircuitNP.accepts C.2 (CircuitNP.seed C.1 w)

end Net

/-- An array with one NAND circuit per output bit. Input wires beyond
the first `n` carry fixed padding. Both input and output lengths may be
zero, since one extra output wire is reserved for the delimiter. -/
structure Layout (n : ℕ) where
  capacity : ℕ
  net : Fin (capacity+1) → Net
  enough : ∀ i, n ≤ (net i).2.width

namespace Layout

variable {n : ℕ}

def encode (L : Layout n) : Message :=
  pack L.capacity (fields fun i => (L.net i).encode)

def run (L : Layout n) (w : Message) : Message :=
  List.ofFn fun i => (L.net i).eval w

def wireCount (L : Layout n) := ∑ i, ((L.net i).1 + 1)

end Layout

/-- A single deterministic polynomially clocked transducer writes a
complete description from unary input length, including all addresses.
Only afterwards are the input bits fed to the circuit. -/
def Direct (f : Message → Message) : Prop :=
  ∃ (L : ∀ n, Layout n) (M : Machine),
    (∀ n, Outputs M n (ones n) (L n).encode) ∧
    ∀ w, CircuitNP.decode ((L w.length).run w) = f w

private theorem pack_equal {a b : ℕ} {u v : Message} (h : pack a u = pack b v) :
    a = b ∧ u = v := by
  have e := congrArg GraphWire.readUnary h
  rw [show GraphWire.readUnary (pack a u) = some (a,u) from GraphWire.readUnary_prefix ..,
    show GraphWire.readUnary (pack b v) = some (b,v) from GraphWire.readUnary_prefix ..] at e
  exact Prod.mk.inj (Option.some.inj e)

private theorem fields_equal {n : ℕ} {u v : Fin n → Word} (h : fields u = fields v) :
    u = v := by
  funext j
  rw [← WordAlgorithmFields.nth u [] j,h,WordAlgorithmFields.nth]

theorem Net.encode_injective : Function.Injective Net.encode := by
  rintro ⟨v,C⟩ ⟨v',D⟩ h
  obtain ⟨rfl,rest⟩ := pack_equal h
  obtain ⟨width,body⟩ := pack_equal rest
  have H := fields_equal body
  have gate (i : Fin (v+1)) : C.left i = D.left i ∧ C.right i = D.right i ∧
      C.nand i = D.nand i ∧ C.constant i = D.constant i := by
    obtain ⟨l,t⟩ := pack_equal (congrFun H i)
    obtain ⟨r,b⟩ := pack_equal t
    exact ⟨Fin.ext l,Fin.ext r,(List.cons.inj b).1,(List.cons.inj (List.cons.inj b).2).1⟩
  have L : C.left = D.left := funext fun j => (gate j).1
  have R : C.right = D.right := funext fun j => (gate j).2.1
  have N : C.nand = D.nand := funext fun j => (gate j).2.2.1
  have K : C.constant = D.constant := funext fun j => (gate j).2.2.2
  change C.width = D.width at width
  cases C
  cases D
  simp only at width L R N K
  subst_vars
  rfl

theorem Layout.encode_injective {n : ℕ} : Function.Injective (Layout.encode (n := n)) := by
  rintro ⟨k,C,hC⟩ ⟨k',D,hD⟩ eq
  obtain ⟨rfl,body⟩ := pack_equal eq
  have E := fields_equal body
  have same : C = D := funext fun i => Net.encode_injective (congrFun E i)
  subst D
  rfl

theorem Layout.size_le {n : ℕ} (L : Layout n) : L.wireCount ≤ L.encode.length := by
  rw [Layout.encode,WordAlgorithmPair.pack_len,fields,GraphWire.encodeVector_length]
  apply le_trans _ ((Nat.le_succ _).trans (Nat.le_add_left ..))
  apply Finset.sum_le_sum
  intro i _
  rw [GraphWire.frame_length,Net.encode,WordAlgorithmPair.pack_len]
  omega

theorem Direct.polynomial {f : Message → Message} (h : Direct f) :
    ∃ L : ∀ n, Layout n, Poly id (fun n => (L n).wireCount) ∧
      ∀ w, CircuitNP.decode ((L w.length).run w) = f w := by
  obtain ⟨L,M,emitted,correct⟩ := h
  refine ⟨L,⟨M.coefficient,M.degree,fun n => ?_⟩,correct⟩
  obtain ⟨a,ran,out⟩ := emitted n
  have bound := M.run_bounds ran
  exact (L n).size_le.trans (out ▸ bound.1.trans bound.2)

section Fields

variable {X : Type} {r n : X → ℕ} {u w : X → Word}
  {z : ∀ x, Fin (n x) → Word}

private theorem assemble (fit : Fits r u) (N : Computes r u (digits n))
    (parts : Given r u n z) : Computes r u (fun x => fields (z x)) := by
  have pieces : Given r u n (fun x i => GraphWire.frame (z x i)) :=
    WordAlgorithmScan.wrap (room fit N) parts
  exact (table fit N pieces).output (fun x => (fields_eq (z x)).symm)

private theorem select (fit : Fits r u) (Z : Computes r u (fun x => fields (z x)))
    (i : ∀ x, Fin (n x)) (I : Computes r u (digits fun x => (i x).val)) :
    Computes r u (fun x => z x (i x)) := by
  apply (WordAlgorithmScan.field fit Z I).output
  intro x
  simpa only [List.append_nil] using WordAlgorithmFields.nth (z x) [] (i x)

private theorem unpack (fit : Fits r u) (pairing : Computes r u (pair n w)) :
    Computes r u (digits n) ∧ Computes r u w := by
  have info := fits_of_computes pairing fit
  exact ⟨pairing.seq (WordAlgorithmPair.head info),pairing.seq (WordAlgorithmPair.tail info)⟩

end Fields

namespace Family

variable (B : Family)

def layout (n : ℕ) : Layout n where
  capacity := B.capacity n
  net i := ⟨_,B.net (key n i.val)⟩
  enough i := (B.inputs n i.val).le

theorem layout_run (w : Message) : (B.layout w.length).run w = B.run w := rfl

theorem describe {X : Type} {r : X → ℕ} {u x : X → Word} (fit : Fits r u)
    (K : Computes r u x) :
    Computes r u (fun p => Net.encode ⟨_,B.net (x p)⟩) := by
  let count := fun p => B.last (x p) + 1
  have last := K.seq ((B.uniform.size.restrict x).raise (fits_of_computes K fit))
  have width := K.seq ((B.uniform.width.restrict x).raise (fits_of_computes K fit))
  have N : Computes r u (digits count) := plus fit last (number fit 1)
  have F := room fit N
  let p := fun j : Range count => j.1
  obtain ⟨a,b,l,d⟩ := B.uniform.access (fun j => x (p j)) (fun j => j.2) F
    ((WordAlgorithmPair.tail F).seq (K.restrict p)) (index fit N)
  have cells : Given r u count (fun y => Net.gate ⟨_,B.net (x y)⟩) :=
    WordAlgorithmPair.mk F l (WordAlgorithmPair.mk F d (cat F a b))
  exact WordAlgorithmPair.mk fit last (WordAlgorithmPair.mk fit width (assemble fit N cells))

theorem describe_all : Computes id (digits id) (fun n => (B.layout n).encode) := by
  have fit : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  have length : Computes id (digits id) (digits id) := identity _ _
  have N := B.count fit length
  have F := room fit N
  have K := WordAlgorithmPair.mk F (GateArithmeticTable.lift fit N length) (index fit N)
  have parts : Given id (digits id) (fun n => B.capacity n+1)
      (fun n i => ((B.layout n).net i).encode) :=
    B.describe (x := fun j : Range (fun n => B.capacity n+1) => key j.1 j.2.val) F K
  exact WordAlgorithmPair.mk fit
    (WordAlgorithmMul.fuel fit length B.coefficient B.degree) (assemble fit N parts)

/-- One finite output program for the entire circuit, including the
separators for the wire and circuit arrays. -/
theorem generator : ∃ M : Machine, ∀ n, Outputs M n (ones n) (B.layout n).encode :=
  WordAlgorithmRelease.machine B.describe_all
    (fits_of_computes B.describe_all (WordAlgorithmJoin.fit.mpr (self _)))

end Family

theorem Uniform.direct {f : Message → Message} (h : Uniform f) : Direct f := by
  obtain ⟨B,bound,correct⟩ := h
  obtain ⟨M,emitted⟩ := B.generator
  refine ⟨B.layout,M,emitted,fun w => ?_⟩
  rw [B.layout_run,correct]
  have decoded := CircuitNP.decode_seed (v := B.capacity w.length) (k := B.capacity w.length+1)
    (f w) (Nat.lt_succ_of_le (bound w)) le_rfl
  rwa [List.take_of_length_le (by rw [List.length_ofFn])] at decoded

private theorem uniform_net {A : Message → Net}
    (code : Computes List.length id (fun x => (A x).encode)) :
    CircuitNP.Uniform (fun x => (A x).1) (fun x => (A x).2) := by
  have F : Fits List.length (id : Message → Message) := self _
  obtain ⟨last,rest⟩ := unpack F (n := fun x => (A x).1)
    (w := fun x => pack (A x).2.width (fields (A x).gate)) code
  obtain ⟨width,body⟩ := unpack F (n := fun x => (A x).2.width)
    (w := fun x => fields (A x).gate) rest
  refine ⟨last,width,?_⟩
  intro X x r u i fit K I
  have Z := K.seq ((body.restrict x).raise (fits_of_computes K fit))
  have gate := select (z := fun p => (A (x p)).gate) fit Z i I
  obtain ⟨L,right⟩ := unpack fit (n := fun p => ((A (x p)).2.left (i p)).val)
    (w := fun p => pack ((A (x p)).2.right (i p)).val
      [(A (x p)).2.nand (i p),(A (x p)).2.constant (i p)]) gate
  obtain ⟨R,both⟩ := unpack fit (n := fun p => ((A (x p)).2.right (i p)).val)
    (w := fun p => [(A (x p)).2.nand (i p),(A (x p)).2.constant (i p)]) right
  exact ⟨WordAlgorithmSlice.take fit both (number fit 1),
    WordAlgorithmSlice.drop fit both (number fit 1),L,R⟩

namespace Layout

variable (L : ∀ n, Layout n)

/-- A fixed extension to unused addresses makes the descriptor
generator total. All calls used by `run` are in range. -/
private def slot (n j : ℕ) : Fin ((L n).capacity+1) :=
  if h : j < (L n).capacity+1 then ⟨j,h⟩ else 0

private def lookup (x : Message) : Net :=
  (L (leading x)).net (slot L (leading x) (x.length - (leading x+1)))

private theorem lookup_key (n : ℕ) (i : Fin ((L n).capacity+1)) :
    lookup L (key n i.val) = (L n).net i := by
  have hl : leading (key n i.val) = n := leading_pack ..
  rw [lookup,hl,key_length,show n+(i.val+1)-(n+1) = i.val by omega,slot,dite_eq_left i.isLt]

private theorem access (h : Computes id (digits id) (fun n => (L n).encode)) :
    CircuitNP.Uniform (fun x => (lookup L x).1) (fun x => (lookup L x).2) := by
  have F : Fits List.length (id : Message → Message) := self _
  have head := WordAlgorithmScan.prefixLen F (identity _ _)
  have word := head.seq ((h.restrict leading).raise (WordAlgorithmJoin.size F head))
  obtain ⟨cap,body⟩ := unpack F (n := fun x => (L (leading x)).capacity)
    (w := fun x => fields (fun i => ((L (leading x)).net i).encode)) word
  have position := WordAlgorithmSub.minus F (WordAlgorithmLength.length F)
    (plus F head (number F 1))
  have test := natLt F position (plus F cap (number F 1))
  let j := fun x : Message => slot L (leading x) (x.length - (leading x+1))
  have J : Computes List.length id (digits fun x => (j x).val) := by
    apply (iteWord F test position (number F 0)).output
    intro x
    simp only [j,slot,id_eq,digits]
    split <;> simp_all
  apply uniform_net (A := lookup L)
  exact select (z := fun x i => ((L (leading x)).net i).encode) F body j J

theorem evaluate (h : Computes id (digits id) (fun n => (L n).encode)) :
    Computes List.length id (fun w => (L w.length).run w) := by
  have U := access L h
  have fit : Fits List.length (id : Message → Message) := self _
  have data := (WordAlgorithmLength.length fit).seq (h.restrict (List.length (α := Bool)))
  obtain ⟨cap,_⟩ := unpack fit (n := fun w : Message => (L w.length).capacity)
    (w := fun w : Message => fields (fun i => ((L w.length).net i).encode)) data
  have N := plus fit cap (number fit 1)
  apply WordAlgorithmTable.bits fit N (g := fun (w : Message) i => ((L w.length).net i).eval w)
  let p := fun j : Range (fun w : Message => (L w.length).capacity+1) => j.1
  let x := fun j => key (p j).length j.2.val
  have F := room fit N
  have W := WordAlgorithmPair.tail F
  have K : Computes _ _ x := WordAlgorithmPair.mk F (HonestImplementationBits.len F W) (index fit N)
  have last := K.seq ((U.size.restrict x).raise (fits_of_computes K F))
  have values := CircuitNP.uniform_assign U F K W
  have bit := WordAlgorithmBit.readBit
    (v := fun j => CircuitNP.assign (lookup L (x j)).2 (p j))
    (i := fun j => Fin.last (lookup L (x j)).1) F values last
  apply bit.output
  intro j
  change [(lookup L (key j.1.length j.2.val)).eval j.1] = [((L j.1.length).net j.2).eval j.1]
  rw [lookup_key]

end Layout

theorem Direct.uniform {f : Message → Message} (h : Direct f) : Uniform f := by
  obtain ⟨L,M,emitted,correct⟩ := h
  have code : Computes id (digits id) (fun n => (L n).encode) :=
    WordAlgorithmInvoke.computes M (WordAlgorithmJoin.fit.mpr (self _)) (self _) emitted
  have fit : Fits List.length (id : Message → Message) := self _
  exact of_computes ((MachineNP.Prepare.decode fit (Layout.evaluate L code)).output correct)

theorem direct_iff (f : Message → Message) : Direct f ↔ Uniform f :=
  ⟨Direct.uniform,Uniform.direct⟩

theorem direct_machine_iff (f : Message → Message) : Direct f ↔
    ∃ M : Machine, ∀ w : Message, Outputs M w.length w (f w) :=
  (direct_iff f).trans (machine_iff f)

end OwfCommit.CircuitBoolean
