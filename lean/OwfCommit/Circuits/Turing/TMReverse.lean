import OwfCommit.Circuits.Turing.TMReverseSingle
import OwfCommit.Circuits.Turing.TMReverseApplications

/-!
# Uniformity with finite multitape Turing transducers

The semantics in CircuitTMReverseBase use two-way infinite tapes,
three symbols and a finite transition table. A transition reads only
the current heads. The machine receives no external clock.

* run_compile and stack_program give both bounded simulations. An
  accepting stack run of r instructions uses 2r − 1 Turing steps. The
  converse uses 8t + 3 stack instructions per step on t tapes.
* packet_output supplies a unary budget on the input tape. Timeout
  becomes an actual rejecting halt within 3k + 2 moves.
* public_machine computes the budget from a unary public parameter
  and accepts arbitrary query lengths. unary_generator needs only
  the ordinary unary length on a total generator.
* uniform_iff identifies the unary generator classes. direct_tm_iff
  and ArrayClock.public_report_iff compare NAND arrays to Turing
  computation on ordinary words and on size-prefixed queries.
* ArrayNetwork.denote_iff preserves the entire adaptive interface.
  The applications include the false-instance source, stopping laws
  and quantum channels with a reference register.
-/
namespace OwfCommit.CircuitTMReverse

open UniformWordMachine (Machine)
open WordAlgorithmTotal (report)

/-- The same exact report has an unclocked Turing evaluator and a NAND
implementation whose complete layout is generated from unary size.
The array limit equals the original public fuel even at size zero. -/
theorem exact_implementations (M : Machine) :
    (∃ D : ArrayClock, D.limit = M.fuel ∧ D.run = M.run) ∧
      Public (fun n w => report (M.run n w)) := by
  obtain ⟨D,limit,ok⟩ := ArrayClock.exists_exact M
  exact ⟨⟨D,limit,ok⟩,(ArrayClock.public_report_iff _).mp ⟨D,ok⟩⟩

end OwfCommit.CircuitTMReverse
