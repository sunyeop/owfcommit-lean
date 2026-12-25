import V19PhaseProofFlips

/-! Bit templates for both marks and a pass-through for the encoded forward circuit. -/
namespace OwfCommit.V19PhaseProofStream

open V19UniformWordMachine V19StackProofCode V19StackProofBranches V19StackProofUnary
local infixr:62 " ▷ₛ " => V19StackProofCode.seq
open V19StackProofCopy V19StackProofSplit
open V19GateStream (unary)
open V19PhaseProofBank
open V19PhaseProofTree V19PhaseProofAtoms
open V19PhaseProofFrame V19PhaseProofBits V19FiniteGateSet
open V19PhaseProofChildren V19PhaseProofBody
open V19PhaseProofWalk
open V19PhaseProofLaunch V19PhaseProofSweep
open V19PhaseProofFlips
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def header : List Atom := [.bit true,.bit true,.digits .p,.digits .t,.bit false]

def atFlag : List Atom := [.bit true,.bit false,.bit false,.bit true,.bit false,.bit false]

def atMatch : List Atom :=
  [.bit true,.bit false,.bit false,.bit true,.bit false,.bit true,.bit true,.digits .p,.bit false]

def matchEnd : List Atom := atMatch ++ atMatch ++ [.bit false]

def markZero : List Atom := atFlag ++ atFlag

theorem header_bits (p t : ℕ) : expand (base p t) header = unary (p+t+2) := by
  simp [expand,header,base,bits,unary_ones,cons_ones,ones_add,
    -List.replicate_append_replicate,List.append_assoc]

theorem match_bits (p t : ℕ) : expand (base p t) matchEnd = markBits (p+2) ++ [false] := by
  have a : expand (base p t) atMatch = packet false (.t (p+2)) := by
    change _ = true :: false :: false :: true :: false :: (unary (p+2) ++ [])
    simp [expand,atMatch,bits,base,unary_ones,cons_ones]
  rw [matchEnd,expand_append,expand_append,a]
  rfl

theorem mark_bits (p t : ℕ) : expand (base p t) markZero = markBits 0 := by rfl

theorem header_run (p t : ℕ) (u : Word) :
    Runs (write header) (bank (base p t) u []) (bank (base p t) u [])
      (unary (p+t+2)) (5*(5*(p+t+2)+2)+1) := by
  rw [← header_bits]
  exact write_run (base_bound (by omega) (by omega)) u [] header

theorem match_run (p t : ℕ) (u : Word) :
    Runs (write matchEnd) (bank (base p t) u []) (bank (base p t) u [])
      (markBits (p+2) ++ [false]) (19*(5*(p+t+2)+2)+1) := by
  rw [← match_bits p t]
  exact write_run (base_bound (by omega) (by omega)) u [] matchEnd

theorem mark_run (p t : ℕ) (u : Word) :
    Runs (write markZero) (bank (base p t) u []) (bank (base p t) u [])
      (markBits 0) (12*(5*(p+t+2)+2)+1) := by
  rw [← mark_bits p t]
  exact write_run (base_bound (by omega) (by omega)) u [] markZero

def stream : Code := drain .input (out Cell)

theorem stream_run (p t : ℕ) (u : Word) :
    Runs stream (bank (base p t) u []) (bank (base p t) [] []) u (2*u.length+1) := by
  induction u with
  | nil => exact repeat_empty rfl
  | cons b u ih =>
    have go := out_run (bank (base p t) u []) b
    rw [← bank_input (base p t) (b :: u) [] u] at go
    rw [List.length_cons,show 2*(u.length+1)+1 = 1+(2*u.length+1)+1 by omega]
    exact drain_more (a := u) (w := [b]) (f := out Cell) (b := b) rfl go
      (by rw [← bank_input (base p t) (b :: u) [] u] at ih; exact ih)

def parse : Code := param .p ▷ₛ param .t

def inputWord (p t : ℕ) (forward : Word) := unary p ++ unary t ++ forward

theorem parse_run (p t : ℕ) (u : Word) :
    Runs parse (bank (base 0 0) (inputWord p t u) []) (bank (base p t) u []) [] (2*p+1+(2*t+1)) := by
  have a := param_run (base 0 0) (unary t ++ u) [] .p p rfl
  have e : upd (base 0 0) .p p = base p 0 := by funext i; cases i <;> rfl
  rw [e] at a
  have m := a.thenDo (param_run (base p 0) u [] .t t rfl)
  rw [base_t] at m
  rw [inputWord,List.append_assoc]
  exact m

end OwfCommit.V19PhaseProofStream
