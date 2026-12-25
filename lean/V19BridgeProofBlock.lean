import V19BridgeProofPhysical
import V19BridgeProofPad

/-! A typed gate block can be loaded from the finite output for the original source and for any subsequent operation, with the correct zero environment. -/
namespace OwfCommit.V19BridgeProofBlock

open ClassicalInteraction NativeSenderOpening
open V19StackProofCode (Word)
open V19NPRowCodec (encodeNat encodeTranscript)
open V19SharedOpeningProgram (Hardware adaptive adaptivePhysical guarded sourcePhysical SourceWord)
open V19SharedOpening (report observe decodeReport)
open V19UniformSender (memory width initialized initializeSource)
open V19BridgeProofFields V19BridgeProofQuery
open V19OpeningLiveSend (graphQuery encode)
open V19RoutineProofTotal (output)
open V19BridgeProofObserve (request native op answer)
open V19BridgeProofDispatch (Outside)
open V19BridgeProofInstall (Installed Call Readback)
open V19GateOpening (Read Send inputBlank)
open V19FiniteGateSet (gates)
open V19UniformSender (Query)
open V19SharedOpeningProgram (guarded_false)
open ProverInstruments (State Action)
noncomputable section
open SimulatorCost (Step)
open V19GateStream (Block)
open V19BridgeProofPad (Correct)
open V19GateStreamPaddingOpening (load adaptive_eq Loaded)
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200

open private OwfCommit.V19SharedOpeningProgram.fromBlock from V19SharedOpeningProgram

def word (p e : ℕ) (l : List (Step gates (2^(p+e)))) : V19SharedOpening.Word (2^p) (2^p) :=
  ⟨e,⟨fun i => finProdFinEquiv (i,0),fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩,
    (pow_add 2 p e) ▸ l⟩

def description (p e : ℕ) (l : List (Step gates (2^(p+e)))) : Block := ⟨p+e,l,[],[]⟩

theorem load_eq (p e : ℕ) (l : List (Step gates (2^(p+e)))) :
    OwfCommit.V19SharedOpeningProgram.fromBlock p (description p e l) (Nat.le_add_right p e) =
      word p e l := by
  let W (m : ℕ) (dim : 2^(p+e) = 2^p*2^m) : V19SharedOpening.Word (2^p) (2^p) :=
    ⟨m,⟨fun i => finProdFinEquiv (i,0),fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩,
      dim ▸ l⟩
  have atEnv (m : ℕ) (h : m = e) (dim : 2^(p+e) = 2^p*2^m) : W m dim = word p e l := by
    subst m
    rfl
  exact atEnv (p+e-p) (Nat.add_sub_cancel_left p e) (by rw [Nat.add_sub_cancel_left,pow_add])

theorem admitted {U : Hardware} {n : ℕ} {v : Word} (p e : ℕ)
    (l : List (Step gates (2^(p+e))))
    (writes : output (U.gates.run n v) = V19GateStream.encode (description p e l)) :
    adaptive U n (2^p) v = some (word p e l) := by
  cases h : U.gates.run n v with
  | none =>
    rw [h] at writes
    have eq := congrArg V19GateStream.decode writes
    rw [V19GateStream.decode_encode] at eq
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
      (V19GateStreamPaddingOpening.load_some_iff _ _ _ _ _).mpr
        ⟨h,(congrArg V19GateStream.decode writes).trans (V19GateStream.decode_encode _)⟩
    rw [adaptive_eq,loaded,Option.map_some]
    let convert (m : ℕ) (d : 2^m = 2^p) (s : m ≤ (description p e l).qubits) :=
      (d ▸ OwfCommit.V19SharedOpeningProgram.fromBlock m (description p e l) s :
        V19SharedOpening.Word (2^p) (2^p))
    have conv (m : ℕ) (eq : m = p) (d : 2^m = 2^p) (s : m ≤ (description p e l).qubits) :
        convert m d s = word p e l := by
      subst m
      exact load_eq p e l
    exact congrArg some (conv _ (Nat.clog_pow _ _ Nat.one_lt_two) dim fit)

theorem source {U : Hardware} {n : ℕ} (p e : ℕ) (l : List (Step gates (2^(p+e))))
    (writes : output (U.gates.run n (Query.source n).encode) =
      V19GateStream.unary p ++ V19GateStream.encode (description p e l)) :
    sourcePhysical U n = ⟨p,word p e l⟩ := by
  have parsed : GraphWire.readUnary (V19GateStream.unary p ++
      V19GateStream.encode (description p e l)) = some (p,V19GateStream.encode (description p e l)) := by
    simp [V19GateStream.unary,List.append_assoc]
  have cast : V19DecodeProofSource.init U n = _ := writes
  have fit : p ≤ (description p e l).qubits := Nat.le_add_right p e
  rw [sourcePhysical,V19DecodeProofSource.rule,cast]
  simp only [V19DecodeProofSource.create,parsed,Option.bind_eq_bind,Option.bind_some,
    V19GateStream.decode_encode,dite_eq_left fit,load_eq,Option.getD_some]

theorem blank (H : Hardware) (n : ℕ) (t : Transcript) (f : Saved) :
    Correct (op H n t f).1 := by
  unfold op adaptivePhysical
  rw [adaptive_eq]
  cases load H n (memory H n) (native H n t f).encode with
  | none => exact fun _ => rfl
  | some s => exact s.word_blank

end
end OwfCommit.V19BridgeProofBlock
