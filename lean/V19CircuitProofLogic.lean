import V19CircuitProofBorrow

/-! Compare the physical gate list for a layer of Boolean tests to a list with ordinary natural addresses. -/
namespace OwfCommit.V19CircuitProofLogic

open V19FiniteGateSet V19SZKPhaseToggle V19FiniteFlagPhase V19GateStream
open V19ReversibleTransducerLogic V19CircuitProofBorrow
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19ReversibleTransducerLogic.controls
  OwfCommit.V19ReversibleTransducerLogic.literalAt
  OwfCommit.V19ReversibleTransducerLogic.literalAt_of_mem
  OwfCommit.V19ReversibleTransducerLogic.termWord
  OwfCommit.V19ReversibleTransducerLogic.wordAt
  OwfCommit.V19ReversibleTransducerLogic.wordFrom
  OwfCommit.V19ReversibleTransducerLogic.distinct from V19ReversibleTransducerLogic

open private OwfCommit.V19OpeningNativeExchange.negated
  OwfCommit.V19OpeningNativeExchange.toggles from V19OpeningNativeExchange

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
    ((OwfCommit.V19OpeningNativeExchange.negated (OwfCommit.V19ReversibleTransducerLogic.controls L t) (OwfCommit.V19ReversibleTransducerLogic.literalAt L t.literals)).map xToggle).map lowered =
      negative (atoms base t) := by
  have correct : t.literals.filter (fun a => !OwfCommit.V19ReversibleTransducerLogic.literalAt L t.literals (L.input a.1)) =
      t.literals.filter (fun p => !p.2) := by
    apply List.filter_congr
    rintro ⟨i,b⟩ hi
    simp only [OwfCommit.V19ReversibleTransducerLogic.literalAt_of_mem L t.literals t.nodup i b hi]
  simp only [OwfCommit.V19OpeningNativeExchange.negated,OwfCommit.V19ReversibleTransducerLogic.controls,List.map_map,List.filter_map,Function.comp_def,negative,atoms,correct]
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
    (OwfCommit.V19ReversibleTransducerLogic.termWord L j t).map rawStep =
      (clause (L.output j).val L.spare.val (atoms src t)).map direct := by
  have count : (OwfCommit.V19ReversibleTransducerLogic.controls L t).length ≤ 4 := by simpa [OwfCommit.V19ReversibleTransducerLogic.controls] using arity
  have addresses : (OwfCommit.V19ReversibleTransducerLogic.controls L t).map Fin.val = (atoms src t).map Prod.fst := by
    simp only [OwfCommit.V19ReversibleTransducerLogic.controls,atoms,List.map_map,Function.comp_def,input]
  unfold OwfCommit.V19ReversibleTransducerLogic.termWord V19OpeningNativeExchange.word OwfCommit.V19OpeningNativeExchange.toggles
  rw [lowered_word]
  simp only [List.map_append,flipped L src input t,exact_gates _ _ _ (OwfCommit.V19ReversibleTransducerLogic.distinct L j t) count,
    addresses,clause]

theorem exact_layer (L : Layout q m k) (src dst spare : ℕ)
    (input : ∀ i, (L.input i).val = src+i.val)
    (output : ∀ i, (L.output i).val = dst+i.val)
    (extra : L.spare.val = spare) (f : Fin k → List (Test m))
    (arity : ∀ j t, t ∈ f j → t.literals.length ≤ 4) :
    (V19ReversibleTransducerLogic.word L f).map rawStep = (layer src dst spare f).map direct := by
  simp only [V19ReversibleTransducerLogic.word,OwfCommit.V19ReversibleTransducerLogic.wordFrom,OwfCommit.V19ReversibleTransducerLogic.wordAt,layer,column,List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  apply List.flatMap_congr
  intro t ht
  rw [term L src input j t (arity j t ht),output,extra]

end OwfCommit.V19CircuitProofLogic
