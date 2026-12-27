import OwfCommit.Arguments.Implementation.Built
import OwfCommit.Arguments.Implementation.Select

/-! Obtain input size bounds from actual serialized blocks. The first-call observer receives the empty transcript and empty control before the outcome. -/
namespace OwfCommit.ArgumentImplementationJobs

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (encoded number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open ArgumentImplementationFields ArgumentImplementationQuery
open SharedOpeningProgram (Hardware guarded)
open SharedOpening (observe decodeReport)
open WordAlgorithmTotal (output)
open SenderMachine (memory width Query)
open ArgumentImplementationDispatch (Tag eitherFits)
open WordAlgorithmPredicate (branch Checks)
open WordAlgorithmEqual (words)
open ArgumentImplementationInstall (guard_observe eval_output)
open ArgumentImplementationCode (Boot Last payload)
open ArgumentImplementationBuilt (FirstReady LastReady seen)
open ArgumentImplementationSelect (Job)
open GateStream (unary)
open ArgumentImplementationInstall (label_length)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

variable {X : Type} {n p : X → ℕ} {u v : X → Word}

abbrev Outcome (e : X → ℕ) := Σ x, Fin (2^e x)

def readBytes (u : X → Word) (e : X → ℕ) (i : Outcome e) :=
  u i.1 ++ encodeNat i.2.val

def gateBytes (n : X → ℕ) (t : X → Transcript) (c : X → Word) (x : X) :=
  payload (n x) (t x) (c x)

structure WritesBoot (n : X → ℕ) {p : X → ℕ} (b : ∀ x, Boot (p x)) : Prop where
  source : Computes n (fun x => unary (n x)) (fun x => unary (p x) ++ (b x).seed.encode)
  first : Computes n (fun x => unary (n x)) (fun x => (b x).first.encode)
  observe : Computes (fun i : Outcome (fun x => (b x).first.env) => n i.1)
    (readBytes (fun x => unary (n x)) _) (fun i => (b i.1).reply i.2)

structure WritesLast (n : X → ℕ) (t : X → Transcript) (c : X → Word) {p : X → ℕ}
    (z : ∀ x, Last (p x)) : Prop where
  prep : Computes n (gateBytes n t c) (fun x => (z x).prepare.encode)
  read : Computes n (gateBytes n t c) (fun x => (z x).read.encode)
  bit : Computes (fun i : Outcome (fun x => (z x).read.env) => n i.1)
    (readBytes (gateBytes n t c) _) (fun i => [(z i.1).reply i.2])
  label : Computes (fun i : Outcome p => n i.1)
    (readBytes (gateBytes n t c) _) (fun i => (z i.1).label i.2)

theorem unary_room (n : X → ℕ) : Fits n (fun x => unary (n x)) :=
  ((self n).add (const _ 1)).mono (by simp [unary])

theorem block_room (input : Fits n u) {a : ∀ x, ArgumentImplementationCode.Block (p x)}
    (writes : Computes n u (fun x => (a x).encode)) :
    Poly n p ∧ Poly n (fun x => (a x).env) := by
  have size : Poly n (fun x => p x + (a x).env) := by
    apply (fits_of_computes writes input).mono
    intro x
    have len := GateStream.decode_size (GateStream.decode_encode (a x).description)
    change p x + (a x).env + (a x).steps.length + 0 + 0 ≤ (a x).encode.length at len
    exact (Nat.le_add_right _ (a x).steps.length).trans len
  exact ⟨size.mono (fun _ => Nat.le_add_right _ _),size.mono (fun _ => Nat.le_add_left _ _)⟩

theorem read_room (input : Fits n u) {e : X → ℕ} (size : Poly n e) :
    Fits (fun i : Outcome e => n i.1) (readBytes u e) := by
  have h := input.add (((const n 2).mul size).add (const n 1))
  apply (h.restrict Sigma.fst).mono
  intro i
  rw [readBytes,List.length_append]
  exact Nat.add_le_add_left (label_length i.2) _

def fence := encodeTranscript [] ++ GraphWire.frame []

def attach (n : X → ℕ) (u : X → Word) (x : X) := unary (n x) ++ fence ++ u x

theorem attach_job (h : Fits n (fun x => unary (n x) ++ u x))
    (work : Computes n (fun x => unary (n x) ++ u x) v) :
    Fits n (attach n u) ∧ Computes n (attach n u) v := by
  have input : Fits n (attach n u) := by
    apply (h.add (const n fence.length)).mono
    intro x
    simp only [attach,List.length_append]
    omega
  have bytes : Computes n (attach n u) (fun x => unary (n x) ++ (fence ++ u x)) :=
    (identity n _).output (by simp [attach])
  obtain ⟨N,W⟩ := parameter input bytes
  have data : Computes n (attach n u) u := (drop input W (number input fence.length)).output (by simp)
  exact ⟨input,(cat input (VerifierInputField.unary input N) data).seq work⟩

variable {b : ∀ x, Boot (p x)} (w : WritesBoot n b)

def WritesBoot.seed (w : WritesBoot n b) : Job :=
  ⟨X,n,_,_,unary_room n,w.source⟩

def WritesBoot.send (w : WritesBoot n b) : Job :=
  let job := attach_job (n := n) (u := fun _ => []) (by simpa using unary_room n)
    (w.first.change (by simp))
  ⟨X,n,_,_,job.1,job.2⟩

def WritesBoot.reply (w : WritesBoot n b) : Job :=
  let e := fun x => (b x).first.env
  let I := Outcome e
  let bound := (block_room (a := fun x => (b x).first) (unary_room n) w.first).2
  let job := attach_job (n := fun i : I => n i.1) (u := fun i => encodeNat i.2.val)
    (read_room (unary_room n) bound) w.observe
  ⟨I,_,_,_,job.1,job.2⟩

variable {t : X → Transcript} {c : X → Word} {z : ∀ x, Last (p x)}

def WritesLast.prepare (w : WritesLast n t c z) (input : Fits n (gateBytes n t c)) : Job :=
  ⟨X,n,_,_,input,w.prep⟩

def WritesLast.distinguish (w : WritesLast n t c z) (input : Fits n (gateBytes n t c)) : Job :=
  ⟨X,n,_,_,input,w.read⟩

def WritesLast.report (w : WritesLast n t c z) (input : Fits n (gateBytes n t c)) : Job :=
  ⟨_,_,_,_,read_room input (block_room (a := fun x => (z x).read) input w.read).2,w.bit⟩

def WritesLast.classify (w : WritesLast n t c z) (input : Fits n (gateBytes n t c)) : Job :=
  ⟨_,_,_,_,read_room input (block_room (a := fun x => (z x).read) input w.read).1,w.label⟩

end OwfCommit.ArgumentImplementationJobs
