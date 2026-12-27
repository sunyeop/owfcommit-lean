import OwfCommit.Circuits.Arithmetic.Borrow

/-! Compare the physical gate list for a layer of Boolean tests to a list with ordinary natural addresses. -/
namespace OwfCommit.GateArithmeticLogic

open FiniteGateSet SZKPhaseToggle FiniteFlagPhase GateStream
open ReversibleTransducerLogic GateArithmeticBorrow
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.ReversibleTransducerLogic.controls
  OwfCommit.ReversibleTransducerLogic.literalAt
  OwfCommit.ReversibleTransducerLogic.literalAt_of_mem
  OwfCommit.ReversibleTransducerLogic.termWord
  OwfCommit.ReversibleTransducerLogic.wordAt
  OwfCommit.ReversibleTransducerLogic.wordFrom
  OwfCommit.ReversibleTransducerLogic.distinct from OwfCommit.Machines.ReversibleTransducerLogic

open private OwfCommit.OpeningNativeExchange.negated
  OwfCommit.OpeningNativeExchange.toggles from OwfCommit.Opening.OpeningNativeExchange

variable {q m k : ℕ}

def direct (g : Raw) : RawStep := ⟨g,false⟩

def negative (l : List (ℕ × Bool)) : List Raw :=
  (l.filter fun p => !p.2).map fun p => .x p.1

def clause (t s : ℕ) (l : List (ℕ × Bool)) : List Raw :=
  negative l ++ gates t s (l.map Prod.fst) ++ negative l

def atoms (base : ℕ) (t : Test m) :=
  t.literals.map fun a => (base+a.1.val,a.2)

def column (src target spare : ℕ) (ts : List (Test m)) :=
  ts.flatMap fun t => clause target spare (atoms src t)

def layer (src dst spare : ℕ) (f : Fin k → List (Test m)) :=
  (List.finRange k).flatMap fun j => column src (dst+j.val) spare (f j)

theorem flipped (L : Layout q m k) (base : ℕ) (input : ∀ i, (L.input i).val = base+i.val)
    (t : Test m) :
    ((OwfCommit.OpeningNativeExchange.negated (OwfCommit.ReversibleTransducerLogic.controls L t) (OwfCommit.ReversibleTransducerLogic.literalAt L t.literals)).map xToggle).map lowered =
      negative (atoms base t) := by
  have correct : t.literals.filter (fun a => !OwfCommit.ReversibleTransducerLogic.literalAt L t.literals (L.input a.1)) =
      t.literals.filter (fun p => !p.2) := by
    apply List.filter_congr
    rintro ⟨i,b⟩ hi
    simp only [OwfCommit.ReversibleTransducerLogic.literalAt_of_mem L t.literals t.nodup i b hi]
  simp only [OwfCommit.OpeningNativeExchange.negated,OwfCommit.ReversibleTransducerLogic.controls,List.map_map,List.filter_map,Function.comp_def,negative,atoms,correct]
  apply List.map_congr_left
  intro a _
  change Raw.x (L.input a.1).val = Raw.x (base+a.1.val)
  rw [input]

theorem lowered_word (w : List (Toggle (Fin q))) :
    (reversibleWord w).map rawStep = (w.map lowered).map direct := by
  simp only [reversibleWord,List.map_map]
  rfl

theorem term (L : Layout q m k) (src : ℕ) (input : ∀ i, (L.input i).val = src+i.val)
    (j : Fin k) (t : Test m) (arity : t.literals.length ≤ 4) :
    (OwfCommit.ReversibleTransducerLogic.termWord L j t).map rawStep =
      (clause (L.output j).val L.spare.val (atoms src t)).map direct := by
  have count : (OwfCommit.ReversibleTransducerLogic.controls L t).length ≤ 4 := by simpa [OwfCommit.ReversibleTransducerLogic.controls] using arity
  have addresses : (OwfCommit.ReversibleTransducerLogic.controls L t).map Fin.val = (atoms src t).map Prod.fst := by
    simp only [OwfCommit.ReversibleTransducerLogic.controls,atoms,List.map_map,Function.comp_def,input]
  unfold OwfCommit.ReversibleTransducerLogic.termWord OpeningNativeExchange.word OwfCommit.OpeningNativeExchange.toggles
  rw [lowered_word]
  simp only [List.map_append,flipped L src input t,exact_gates _ _ _ (OwfCommit.ReversibleTransducerLogic.distinct L j t) count,
    addresses,clause]

theorem exact_layer (L : Layout q m k) (src dst spare : ℕ)
    (input : ∀ i, (L.input i).val = src+i.val)
    (output : ∀ i, (L.output i).val = dst+i.val)
    (extra : L.spare.val = spare) (f : Fin k → List (Test m))
    (arity : ∀ j t, t ∈ f j → t.literals.length ≤ 4) :
    (ReversibleTransducerLogic.word L f).map rawStep = (layer src dst spare f).map direct := by
  simp only [ReversibleTransducerLogic.word,OwfCommit.ReversibleTransducerLogic.wordFrom,OwfCommit.ReversibleTransducerLogic.wordAt,layer,column,List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  apply List.flatMap_congr
  intro t ht
  rw [term L src input j t (arity j t ht),output,extra]

end OwfCommit.GateArithmeticLogic
