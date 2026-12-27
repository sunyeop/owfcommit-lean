import OwfCommit.Circuits.GateLists.GatesStringNand
import OwfCommit.Circuits.GateLists.Layer
import OwfCommit.Circuits.Simulation.SimulatorDriver
import OwfCommit.Strings.Packet
import OwfCommit.Strings.Reach

/-!
# Fixed array dimensions for every branch of a string sender

A single polynomial shape, generated from the security parameter, works
on every bounded history. This includes each intermediate send query and
each terminal query in the support of the experiment. Padding preserves
every spectator sector. The cost of the shape and enable generators is
charged even at disabled addresses.
-/

namespace OwfCommit.CircuitStringCommitment

open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits plus size)
open ArgumentImplementationJobs (unary_room)
open StackProgramCode (Word)
open SharedOpening (blankState)
open StringCommitment (Tape Legal Traffic Public Generated)
open CircuitGates (Circuit size_polynomial)
open CircuitModel (array array_entry pair)
open CircuitBorn (widen widen_raw)
open CircuitSimulatorMask (UniformAccess access)
open CircuitSimulatorDriver (Driver Describes generate)
open VerifierInputList (Commands)
open GateStream (rawStep)
open private OwfCommit.StringCommitment.traffic_fits from OwfCommit.Strings.Packet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2200

variable {m : ℕ → ℕ} (P : BitProtocol) (A : Sender m)

/-- Allow even histories assembled using inconsistent receiver tapes. -/
def Eligible (z : Query) : Prop :=
  Legal P A.compile z.n (z.history,z.control) ∧ z.history.length ≤ m z.n * P.rounds z.n

abbrev Site := {z : Query // Eligible P A z}

variable {P A}

private theorem past (a : Uniform A) (n i : ℕ) (x : Result A n)
    (mem : x ∈ (batch P A n (([],[]),blankState 0) i).support) :
    x.1.1.length = i * P.rounds n ∧ Legal P A.compile n x.1 := by
  rw [batch_eq P A n a] at mem
  have init : Legal P A.compile n ([],[]) := ⟨by simp [Traffic],Nat.zero_le _⟩
  have l := StringCommitment.many_reach a.compile n ([],[]) i (blankState 0) x init mem
  exact ⟨by simpa using l.1,l.2.1⟩

theorem send_eligible (a : Uniform A) (n : ℕ) (i : Fin (m n)) (j : Fin (P.rounds n))
    (r : Tape P n) (x y : Result A n)
    (hx : x ∈ (batch P A n (([],[]),blankState 0) i.val).support)
    (hy : y ∈ (play P A n x r j.val).support) :
    Eligible P A ⟨n,x.1.1 ++ y.1.1,y.1.2⟩ := by
  obtain ⟨L,h,c⟩ := past a n i.val x hx
  rw [play_eq P A n a] at hy
  obtain ⟨R,k,d⟩ := StringCommitment.rounds_reach a.compile n x.1.1 r x.1.2 j.val x.2 y c hy
  refine ⟨⟨?_,d⟩,?_⟩
  · intro z hz
    exact (List.mem_append.mp hz).elim (h z) (k z)
  · simp only [List.length_append,L,R]
    exact (Nat.add_le_add_left j.isLt.le _).trans (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ i.isLt)

theorem terminal_eligible (a : Uniform A) (n : ℕ) (x : Result A n)
    (hx : x ∈ (committed P A n).support) : Eligible P A ⟨n,x.1.1,x.1.2⟩ := by
  obtain ⟨L,c⟩ := past (P := P) a n (m n) x hx
  exact ⟨c,L.le⟩

theorem query_fits (ok : Public P) (a : Uniform A) (M : Poly id m) :
    Fits (fun z : Site P A => z.val.n) (fun z => z.val.word) := by
  let n := fun z : Site P A => z.val.n
  have L : Poly n (fun z => z.val.history.length) :=
    ((M.mul (size (unary_room id) ok.rounds)).restrict n).mono fun z => z.property.2
  have H := OwfCommit.StringCommitment.traffic_fits ok a.compile
    (h := fun z : Site P A => z.val.history) (fun z => z.property.1.1) L
  have T : Fits n (fun z => z.val.control) :=
    ((size (unary_room id) a.cap).restrict n).mono fun z => z.property.1.2
  exact WordAlgorithmPair.bounded (self n) (WordAlgorithmSlice.joinBound H T)

variable {X : Type} {n q Q T : X → ℕ} {u : X → Word} {C : ∀ x, Circuit (q x)}

/-- A common array with a length-generated NAND driver. The input to the
driver contains the query. Neither the original sequence of commands nor
the history appears in the array dimensions. -/
def Padded (u : X → Word) (Q T : X → ℕ) (C : ∀ x, Circuit (q x)) : Prop :=
  ∃ (D : ∀ x, Circuit (Q x)) (d : Driver) (fit : ∀ x, q x ≤ Q x),
    Describes d u D ∧ ∀ x,
      d.charge (u x) (D x) ≤ T x ∧ (D x).depth = Q x ∧
      ∀ (i j : Fin (2^q x)) (r s : Fin (2^(Q x-q x))),
        (D x).matrix (pair (fit x) i r) (pair (fit x) j s) =
          if r = s then (C x).matrix i j else 0

theorem Padded.mono {T' : X → ℕ} (h : Padded u Q T C) (le : ∀ x, T x ≤ T' x) :
    Padded u Q T' C := by
  obtain ⟨D,d,fit,desc,ok⟩ := h
  exact ⟨D,d,fit,desc,fun x => ⟨(ok x).1.trans (le x),(ok x).2⟩⟩

theorem padded (input : Fits n u) (B : Poly n Q)
    (shape : Computes (fun x => (u x).length) u (digits Q))
    (cmd : Commands (fun x => (u x).length) u (fun x => (C x).word.map rawStep))
    (bound : ∀ x, q x + (C x).size ≤ Q x) :
    ∃ T, Poly id T ∧ Padded u Q (T ∘ n) C := by
  have fit (x) := (Nat.le_add_right _ _).trans (bound x)
  have steps (x) : (C x).word.length ≤ Q x :=
    (C x).word_length_le.trans ((Nat.le_add_left _ _).trans (bound x))
  let D := fun x => array (Q x) (Q x) (fit x) (C x).word
  have L : Commands (fun x => (u x).length) u
      (fun x => (widen (C x).word (fit x)).map rawStep) :=
    cmd.output (fun x => by simp only [widen_raw])
  have H : UniformAccess u D := access (t := Q)
    (w := fun x => widen (C x).word (fit x)) L
  have depth (x) : (D x).depth = Q x := rfl
  obtain ⟨d,desc⟩ := generate (C := D) shape shape H
  obtain ⟨K,l,cost⟩ := d.polynomial (C := D) input B B
  refine ⟨fun k => K*(k+1)^l,⟨K,l,fun _ => le_rfl⟩,D,d,fit,desc,
    fun x => ⟨cost x,depth x,?_⟩⟩
  intro i j r s
  unfold D
  rw [array_entry _ _ (steps x),Circuit.exact_run]

theorem span_poly (I : Indexed n u C) (input : Fits n u) (width : Computes n u (digits q)) :
    Poly n (fun x => q x + (C x).size) :=
  (size input width).add (size_polynomial (C := C) input width I.depth)

/-- Same width and sweep count for each phase. A common time bound covers
each of the three drivers, including all padded positions. -/
structure Arrays (P : BitProtocol) (A : Sender m) (B t : ℕ → ℕ) : Prop where
  send : Padded (fun z : Site P A => z.val.word) (fun z => B z.val.n) (fun z => t z.val.n)
    (fun z => A.send z.val.n z.val.history z.val.control)
  prepare : Padded (fun z : Site P A => z.val.word) (fun z => B z.val.n) (fun z => t z.val.n)
    (fun z => A.prepare z.val.n z.val.history z.val.control)
  read : Padded (fun z : Site P A => z.val.word) (fun z => B z.val.n) (fun z => t z.val.n)
    (fun z => A.read z.val.n z.val.history z.val.control)

/-- A polynomial bound on the number of sessions suffices for the array
estimate. No algorithm generating the string length is used here. -/
theorem fixed_arrays (ok : Public P) (a : NandUniform A) (M : Poly id m) :
    ∃ B t : ℕ → ℕ, NandGenerated B ∧ Arrays P A B t ∧
      Poly id t ∧ Poly id (fun k => (m k * P.rounds k + 2) * t k) := by
  let n := fun z : Site P A => z.val.n
  let u := fun z : Site P A => z.val.word
  let z := fun x : Site P A => x.val
  have input : Fits n u := query_fits ok a.uniform M
  have R := parse_query z input (identity _ _)
  have width := a.uniform.width.get input R.security
  obtain ⟨anc,S⟩ := a.uniform.send R
  have s := span_poly S input (plus input width anc)
  have p := span_poly (a.uniform.prepare R) input width
  have r := span_poly (a.uniform.read R) input width
  obtain ⟨K,l,bound⟩ := (s.add p).add r
  let B := fun k : ℕ => K*(k+1)^l
  have gen : Generated B := WordAlgorithmMul.fuel
    (unary_room id) TerminalCircuitOutput.clock K l
  have base : Fits (fun x => (u x).length) u := self _
  have req := parse_query z base (identity _ _)
  have shape := gen.get base req.security
  have polyB : Poly n (B ∘ n) := ⟨K,l,fun _ => le_rfl⟩
  have w := a.uniform.width.get base req.security
  obtain ⟨e,s'⟩ := a.uniform.send req
  obtain ⟨t₁,b₁,H₁⟩ := padded input polyB shape (s'.code base (plus base w e))
    (fun x => (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (bound x)))
  obtain ⟨t₂,b₂,H₂⟩ := padded input polyB shape ((a.uniform.prepare req).code base w)
    (fun x => (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (bound x)))
  obtain ⟨t₃,b₃,H₃⟩ := padded input polyB shape ((a.uniform.read req).code base w)
    (fun x => (Nat.le_add_left _ _).trans (bound x))
  have time := (b₁.add b₂).add b₃
  refine ⟨B,fun k => t₁ k + t₂ k + t₃ k,nand_generated_iff.mpr gen,
    ⟨H₁.mono ?_,H₂.mono ?_,H₃.mono ?_⟩,time,
    ((M.mul (size (unary_room id) ok.rounds)).add (const id 2)).mul time⟩
  · exact fun _ => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · exact fun _ => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  · exact fun _ => Nat.le_add_left _ _

open CircuitSimulatorDriver (Decoder)
open TerminalCircuitArm (desc desc_length)
open WordAlgorithmSlice (joinBound)

/-- Correct on every query, with a security-parameter bound on legal
inputs. A decoder includes its own unary layout generator. -/
def Costed {Y : Type} (n : Y → ℕ) (legal : Y → Prop) (u v : Y → Word)
    (t : ℕ → ℕ) : Prop :=
  ∃ d : Decoder, ∀ y, d.run (u y) = v y ∧ (legal y → d.cost (u y).length ≤ t (n y))

theorem Nand.costed {Y : Type} {n : Y → ℕ} {legal : Y → Prop} {u v : Y → Word}
    (a : Nand u v) (fit : Fits (fun y : Subtype legal => n y.val) (fun y => u y.val)) :
    ∃ t, Poly id t ∧ Costed n legal u v t := by
  obtain ⟨f,F,h⟩ := a
  obtain ⟨d,rfl⟩ := Decoder.of_uniform F
  obtain ⟨K,k,H⟩ := d.budget_poly fit
  exact ⟨fun j => K*(j+1)^k,⟨K,k,fun _ => le_rfl⟩,d,
    fun y => ⟨h y,fun hy => (d.cost_le le_rfl).trans (H ⟨y,hy⟩)⟩⟩

theorem Costed.mono {Y : Type} {n : Y → ℕ} {legal : Y → Prop} {u v : Y → Word}
    {s t : ℕ → ℕ} (h : Costed n legal u v s) (le : ∀ k, s k ≤ t k) :
    Costed n legal u v t := by
  obtain ⟨d,k⟩ := h
  exact ⟨d,fun y => ⟨(k y).1,fun hy => ((k y).2 hy).trans (le _)⟩⟩

/-- Costs for a single evaluation of each classical label. Every possible
measurement outcome and every opening index are covered. -/
structure Labels (P : BitProtocol) (A : Sender m) (t : ℕ → ℕ) : Prop where
  ancillas : Costed Query.n (Eligible P A) Query.word
    (digits fun z => A.env z.n z.history z.control) t
  message : Costed (fun z => z.1.n) (fun z => Eligible P A z.1)
    (observation A) (fun z => (reported A z).1) t
  next : Costed (fun z => z.1.n) (fun z => Eligible P A z.1)
    (observation A) (fun z => (reported A z).2) t
  bit : Costed (fun z => z.1.1.n) (fun z => Eligible P A z.1.1)
    (coordinate A) (fun z => [(opened A z).1]) t
  witness : Costed (fun z => z.1.1.n) (fun z => Eligible P A z.1.1)
    (coordinate A) (fun z => (opened A z).2) t
  accept : Costed (fun z => z.1.n) (fun z => Eligible P A z.1)
    (privateWord A) (fun z => [A.accept z.1.n z.1.history z.1.control z.2]) t

theorem fixed_labels (ok : Public P) (a : NandUniform A) (M : Poly id m) :
    ∃ t, Poly id t ∧ Labels P A t := by
  have base := query_fits ok a.uniform M
  have cap := size (unary_room id) a.uniform.cap
  have width := size (unary_room id) a.uniform.width
  let send := fun z : Outcome A => Eligible P A z.1
  let final := fun z : Register A => Eligible P A z.1
  let coord := fun z : Opening A => Eligible P A z.1.1
  let v := fun z : Subtype send => (⟨z.val.1,z.property⟩ : Site P A)
  let w := fun z : Subtype final => (⟨z.val.1,z.property⟩ : Site P A)
  let i := fun z : Subtype coord => (⟨z.val.1,z.property⟩ : Subtype final)
  have obs : Fits (fun z : Subtype send => z.val.1.n) (fun z => observation A z.val) := by
    apply joinBound (base.restrict v)
    exact (cap.restrict (fun z : Subtype send => z.val.1.n)).mono
      fun z => (desc_length z.val.2).le.trans (a.env _ _ _)
  have reg : Fits (fun z : Subtype final => z.val.1.n) (fun z => privateWord A z.val) := by
    apply joinBound (base.restrict w)
    exact (width.restrict (fun z : Subtype final => z.val.1.n)).mono
      fun z => (desc_length z.val.2).le
  have key : Fits (fun z : Subtype coord => z.val.1.1.n)
      (fun z => coordinate A z.val) :=
    WordAlgorithmPair.bounded
      ((M.restrict (fun z : Subtype coord => z.val.1.1.n)).mono fun z => z.val.2.isLt.le)
      (reg.restrict i)
  obtain ⟨b₁,p₁,h₁⟩ := a.ancillas.costed (n := Query.n) (legal := Eligible P A) base
  obtain ⟨b₂,p₂,h₂⟩ := a.message.costed (n := fun z => z.1.n) (legal := send) obs
  obtain ⟨b₃,p₃,h₃⟩ := a.next.costed (n := fun z => z.1.n) (legal := send) obs
  obtain ⟨b₄,p₄,h₄⟩ := a.bit.costed (n := fun z => z.1.1.n) (legal := coord) key
  obtain ⟨b₅,p₅,h₅⟩ := a.witness.costed (n := fun z => z.1.1.n) (legal := coord) key
  obtain ⟨b₆,p₆,h₆⟩ := a.accept.costed (n := fun z => z.1.n) (legal := final) reg
  refine ⟨_,((p₁.add p₂).add p₃).add ((p₄.add p₅).add p₆),
    h₁.mono ?_,h₂.mono ?_,h₃.mono ?_,h₄.mono ?_,h₅.mono ?_,h₆.mono ?_⟩
  all_goals intro k; omega

/-- Charge one send array and three classical calls per exchange, both
terminal arrays, two label calls per opening coordinate and the final
acceptance label. This counts the indexed functions on their arguments.
It does not enumerate basis states of the retained register. -/
def Budget (P : BitProtocol) (A : Sender m) : Prop :=
  ∃ B s t : ℕ → ℕ, NandGenerated B ∧ Arrays P A B s ∧ Labels P A t ∧
    Poly id s ∧ Poly id t ∧ Poly id (fun k =>
      (m k * P.rounds k + 2) * s k + (3 * (m k * P.rounds k) + 2 * m k + 1) * t k)

theorem fixed_budget (ok : Public P) (a : NandUniform A) (M : Poly id m) :
    Budget P A := by
  obtain ⟨B,s,b,arrays,S,U⟩ := fixed_arrays ok a M
  obtain ⟨t,T,labels⟩ := fixed_labels ok a M
  have calls := (((const id 3).mul (M.mul (size (unary_room id) ok.rounds))).add
    ((const id 2).mul M)).add (const id 1)
  exact ⟨B,s,t,b,arrays,labels,S,T,U.add (calls.mul T)⟩

open scoped ENNReal

/-- For the constructed protocol the same uniform sender has both a fixed
polynomial implementation budget and negligible distinguishing gap.
Generation of the length is used for the security conclusion. -/
theorem budget_and_binding {d : ℕ → ℕ} {f : FunctionFamily d}
    (hf : LengthNormalization.Secure f) (M : NandGenerated m) (a : NandUniform A) :
    Budget (ProtocolConstructionEndpoint.protocol hf) A ∧
      Negligible (fun n => ENNReal.ofReal |gap (ProtocolConstructionEndpoint.protocol hf) A n|) :=
  ⟨fixed_budget (StringCommitment.public_protocol hf) a (StringCommitment.length_poly (nand_generated_iff.mp M)),
    nand_binding hf M A a⟩

end OwfCommit.CircuitStringCommitment
