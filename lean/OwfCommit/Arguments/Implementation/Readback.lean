import OwfCommit.Arguments.Implementation.Jobs

/-! Translate the physical variable-width observer address to the full basis bit vector. Preserve the exact transcript and saved-control prefix for the two terminal handlers. -/
namespace OwfCommit.ArgumentImplementationReadback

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
open ArgumentImplementationJobs (Outcome readBytes gateBytes read_room)
open ArgumentImplementationQuery (query external)
open ArgumentImplementationFields (measured)
open ArgumentImplementationCode (payload)
open FiniteGateSet (basis)
open SenderMachine (Query)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.SenderMachine.Query.payload from OwfCommit.Model.SenderMachine

variable {X : Type} {n p : X → ℕ} {c : X → Word} {t : X → Transcript}

def address (v : X → Word) (p : X → ℕ) (i : Outcome p) :=
  v i.1 ++ List.ofFn ((basis (p i.1)).symm i.2)

theorem split {s : X → Word} (h : Fits n (fun x => gateBytes n t c x ++ s x)) :
    Computes n (fun x => gateBytes n t c x ++ s x) (gateBytes n t c) ∧
    Computes n (fun x => gateBytes n t c x ++ s x) s := by
  let q := gateBytes n t c
  let v := fun x => q x ++ s x
  have bytes : Computes n v (fun i => query (n i) 0 (t i) (c i) ++ s i) := by
    apply (cat h (literal h [false,true,false,false]) (identity n v)).output
    intro i
    have z : encodeNat 0 = [false] := rfl
    simp [v,q,gateBytes,query,Query.encode,OwfCommit.SenderMachine.Query.payload,
      payload,z,List.append_assoc]
  obtain ⟨_,_,_,L⟩ := external h bytes
  have headSize : Computes n v (digits fun i => (q i).length) :=
    numEq (minus h (len h (identity n v)) (len h L)) (by intro i; simp [v])
  exact ⟨(take h (identity n v) headSize).output (by intro i; simp [v,q]),L⟩

theorem restore (input : Fits n (gateBytes n t c)) (P : Computes n (gateBytes n t c) (digits p)) :
    Computes (fun i : Outcome p => n i.1) (readBytes (gateBytes n t c) p) (address (gateBytes n t c) p) := by
  let I := Outcome p
  let f := fun i : I => i.1
  have h := read_room input (size input P)
  obtain ⟨body,L⟩ := split (n := fun i : I => n (f i)) (t := fun i => t (f i))
    (c := fun i => c (f i)) (s := fun i => encodeNat i.2.val) h
  have K := body.seq (P.restrict f)
  have O := measured (i := fun i : I => i.2) h K L
  exact cat h body O

theorem basis_fields (input : Fits n (gateBytes n t c)) (P : Computes n (gateBytes n t c) (digits p)) :
    let r := fun i : Outcome p => n i.1
    let v := address (gateBytes n t c) p
    Fits r v ∧ Computes r v (fun i => gateBytes n t c i.1) ∧
      Computes r v (fun i => List.ofFn ((basis (p i.1)).symm i.2)) := by
  let I := Outcome p
  have h := fits_of_computes (restore input P) (read_room input (size input P))
  exact ⟨h,split (n := fun i : I => n i.1) (t := fun i => t i.1)
    (c := fun i => c i.1) (s := fun i => List.ofFn ((basis (p i.1)).symm i.2)) h⟩

end OwfCommit.ArgumentImplementationReadback
