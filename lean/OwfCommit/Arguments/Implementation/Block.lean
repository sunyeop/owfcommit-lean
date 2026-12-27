import OwfCommit.Arguments.Implementation.Physical
import OwfCommit.Arguments.Implementation.Pad

/-! A typed gate block can be loaded from the finite output for the original source and for any subsequent operation, with the correct zero environment. -/
namespace OwfCommit.ArgumentImplementationBlock

open ClassicalInteraction NativeSenderOpening
open StackProgramCode (Word)
open NPRowCodec (encodeNat encodeTranscript)
open SharedOpeningProgram (Hardware adaptive adaptivePhysical guarded sourcePhysical SourceWord)
open SharedOpening (report observe decodeReport)
open SenderMachine (memory width initialized initializeSource)
open ArgumentImplementationFields ArgumentImplementationQuery
open OpeningLiveSend (graphQuery encode)
open WordAlgorithmTotal (output)
open ArgumentImplementationObserve (request native op answer)
open ArgumentImplementationDispatch (Outside)
open ArgumentImplementationInstall (Installed Call Readback)
open GateOpening (Read Send inputBlank)
open FiniteGateSet (gates)
open SenderMachine (Query)
open SharedOpeningProgram (guarded_false)
open ProverInstruments (State Action)
noncomputable section
open SimulatorCost (Step)
open GateStream (Block)
open ArgumentImplementationPad (Correct)
open GateStreamPaddingOpening (load adaptive_eq Loaded)
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200

open private OwfCommit.SharedOpeningProgram.fromBlock from OwfCommit.Model.SharedOpeningProgram

def word (p e : ℕ) (l : List (Step gates (2^(p+e)))) : SharedOpening.Word (2^p) (2^p) :=
  ⟨e,⟨fun i => finProdFinEquiv (i,0),fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩,
    (pow_add 2 p e) ▸ l⟩

def description (p e : ℕ) (l : List (Step gates (2^(p+e)))) : Block := ⟨p+e,l,[],[]⟩

theorem load_eq (p e : ℕ) (l : List (Step gates (2^(p+e)))) :
    OwfCommit.SharedOpeningProgram.fromBlock p (description p e l) (Nat.le_add_right p e) =
      word p e l := by
  let W (m : ℕ) (dim : 2^(p+e) = 2^p*2^m) : SharedOpening.Word (2^p) (2^p) :=
    ⟨m,⟨fun i => finProdFinEquiv (i,0),fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩,
      dim ▸ l⟩
  have atEnv (m : ℕ) (h : m = e) (dim : 2^(p+e) = 2^p*2^m) : W m dim = word p e l := by
    subst m
    rfl
  exact atEnv (p+e-p) (Nat.add_sub_cancel_left p e) (by rw [Nat.add_sub_cancel_left,pow_add])

theorem admitted {U : Hardware} {n : ℕ} {v : Word} (p e : ℕ)
    (l : List (Step gates (2^(p+e))))
    (writes : output (U.gates.run n v) = GateStream.encode (description p e l)) :
    adaptive U n (2^p) v = some (word p e l) := by
  cases h : U.gates.run n v with
  | none =>
    rw [h] at writes
    have eq := congrArg GateStream.decode writes
    rw [GateStream.decode_encode] at eq
    cases eq
  | some out =>
    rw [h] at writes
    change out.output = _ at writes
    have fit : Nat.clog 2 (2^p) ≤ (description p e l).qubits := by
      rw [Nat.clog_pow _ _ Nat.one_lt_two]
      exact Nat.le_add_right p e
    have dim : 2^Nat.clog 2 (2^p) = 2^p := by rw [Nat.clog_pow _ _ Nat.one_lt_two]
    let L : Loaded (2^p) := ⟨out,description p e l,dim,fit⟩
    have loaded : load U n (2^p) v = some L :=
      (GateStreamPaddingOpening.load_some_iff _ _ _ _ _).mpr
        ⟨h,(congrArg GateStream.decode writes).trans (GateStream.decode_encode _)⟩
    rw [adaptive_eq,loaded,Option.map_some]
    let convert (m : ℕ) (d : 2^m = 2^p) (s : m ≤ (description p e l).qubits) :=
      (d ▸ OwfCommit.SharedOpeningProgram.fromBlock m (description p e l) s :
        SharedOpening.Word (2^p) (2^p))
    have conv (m : ℕ) (eq : m = p) (d : 2^m = 2^p) (s : m ≤ (description p e l).qubits) :
        convert m d s = word p e l := by
      subst m
      exact load_eq p e l
    exact congrArg some (conv _ (Nat.clog_pow _ _ Nat.one_lt_two) dim fit)

theorem source {U : Hardware} {n : ℕ} (p e : ℕ) (l : List (Step gates (2^(p+e))))
    (writes : output (U.gates.run n (Query.source n).encode) =
      GateStream.unary p ++ GateStream.encode (description p e l)) :
    sourcePhysical U n = ⟨p,word p e l⟩ := by
  have parsed : GraphWire.readUnary (GateStream.unary p ++
      GateStream.encode (description p e l)) = some (p,GateStream.encode (description p e l)) := by
    simp [GateStream.unary,List.append_assoc]
  have cast : VerifierInputSource.init U n = _ := writes
  have fit : p ≤ (description p e l).qubits := Nat.le_add_right p e
  rw [sourcePhysical,VerifierInputSource.rule,cast]
  simp only [VerifierInputSource.create,parsed,Option.bind_eq_bind,Option.bind_some,
    GateStream.decode_encode,dite_eq_left fit,load_eq,Option.getD_some]

theorem blank (H : Hardware) (n : ℕ) (t : Transcript) (f : Saved) :
    Correct (op H n t f).1 := by
  unfold op adaptivePhysical
  rw [adaptive_eq]
  cases load H n (memory H n) (native H n t f).encode with
  | none => exact fun _ => rfl
  | some s => exact s.word_blank

end
end OwfCommit.ArgumentImplementationBlock
