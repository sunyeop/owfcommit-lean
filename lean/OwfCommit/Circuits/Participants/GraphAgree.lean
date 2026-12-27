import OwfCommit.Circuits.Participants.Games
import OwfCommit.Circuits.Uniform.Network

/-!
# What the graph interaction can observe

The two-bit phase tag is followed by the actual unary security parameter.
Only this prefix is used here. Everything after it may be arbitrary. The
clock used to bound an output word can change, provided the word itself
and all the quantum operations on these queries stay the same.
-/
namespace OwfCommit.CircuitModel

open ArgumentReduction RelationExecution ClassicalInteraction
open SharedOpeningProgram (Query)
open WordAlgorithmPair (pack)
open SharedOpening (decodeReport blankState)
open NPGenerator (Generator statement)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2400

def Frame (n : ℕ) (w : Message) : Prop :=
  ∃ t u : Message, t.length = 2 ∧ w = t ++ pack n u

namespace Frame

theorem append {n : ℕ} {w : Message} (h : Frame n w) (u : Message) : Frame n (w ++ u) := by
  obtain ⟨t,v,ok,rfl⟩ := h
  exact ⟨t,v ++ u,ok,by simp [pack,List.append_assoc]⟩

theorem source (n : ℕ) : Frame n (Query.source n).encode := by
  exact ⟨[false,false],[],rfl,rfl⟩

theorem start (n : ℕ) (row) : Frame n (Query.start n row).encode := by
  exact ⟨[false,true],NPRowCodec.encode SharedOpening.controlCodec row,rfl,by simp [Query.encode,GateStream.unary,pack,
    StackProgramUnary.ones,List.append_assoc]⟩

open private OwfCommit.SharedOpeningProgram.Query.edgeWord from OwfCommit.Model.SharedOpeningProgram

theorem send (n : ℕ) (row) (e) (t) : Frame n (Query.send n row e t).encode := by
  refine ⟨[true,false],NPRowCodec.encode SharedOpening.controlCodec row ++
    OwfCommit.SharedOpeningProgram.Query.edgeWord e ++ NPRowCodec.encodeTranscript t,rfl,?_⟩
  simp [Query.encode,GateStream.unary,pack,StackProgramUnary.ones,List.append_assoc]

theorem answer (n : ℕ) (row) (b) : Frame n (Query.answer n row b).encode := by
  refine ⟨[true,true],NPRowCodec.encode SharedOpening.controlCodec row ++ [b],rfl,?_⟩
  simp [Query.encode,GateStream.unary,pack,StackProgramUnary.ones,List.append_assoc]

end Frame

structure Agrees (A B : Interface) : Prop where
  initial : A.source = B.source
  gate : ∀ n d w, Frame n w → w.take 1 = [true] → A.load n d w = B.load n d w
  reader : ∀ n w, Frame n w → A.read n w = B.read n w

namespace Agrees
variable {A B : Interface} {R : Relation} (h : Agrees A B)
include h

theorem symm : Agrees B A :=
  ⟨h.initial.symm,fun n d w hw flag => (h.gate n d w hw flag).symm,
    fun n w hw => (h.reader n w hw).symm⟩

theorem act (n d : ℕ) (w : Message) (hw : Frame n w)
    (flag : w.take 1 = [true]) : A.act n d w = B.act n d w := by
  have eq : A.select n d w = B.select n d w := by
    unfold Interface.select
    rw [h.gate n d w hw flag]
  rw [Interface.act,eq,Interface.act]
  unfold Interface.actOn
  congr 1
  funext i
  simp only [Interface.result,h.reader n _ (hw.append _)]

theorem false_imp (ok : A.FalseOnly R) : B.FalseOnly R := by
  obtain ⟨src,_,read⟩ := h
  cases A
  cases B
  dsimp only at src
  cases src
  intro n i hi
  specialize ok n i hi
  unfold Interface.sourceInput at ok ⊢
  rw [← read _ _ ((Frame.source _).append _)]
  exact ok

theorem false_iff (R : Relation) : A.FalseOnly R ↔ B.FalseOnly R :=
  ⟨h.false_imp,h.symm.false_imp⟩

open private OwfCommit.NPGenerator.Generator.pathLaw
  OwfCommit.NPGenerator.Generator.sample from OwfCommit.Arguments.Provers.Generator

omit h in
private theorem sample_ext (x y : FalseSample R) (s : x.statement = y.statement)
    (p : x.prover = y.prover) : x = y := by
  cases x
  cases y
  cases s
  cases p
  rfl

theorem law (a : A.FalseOnly R) (b : B.FalseOnly R) (n : ℕ) :
    (A.generate a n).law = (B.generate b n).law := by
  obtain ⟨src,_,read⟩ := h
  cases A
  cases B
  dsimp only at src
  cases src
  unfold Generator.law
  refine congrArg (fun g => PMF.map g _) ?_
  funext i
  refine sample_ext _ _ ?_ rfl
  simp only [OwfCommit.NPGenerator.Generator.sample,Interface.generate,Interface.report_eq,
    Interface.sourceInput]
  exact read _ _ ((Frame.source _).append _)

theorem strategy (a : A.FalseOnly R) (b : B.FalseOnly R) :
    A.strategy a = B.strategy b := by
  unfold Interface.strategy
  congr 1
  · exact funext (h.law a b)
  · funext n x G
    exact h.reader _ _ (Frame.start _ _)
  · funext P n x G d
    congr 1
    · funext j e earlier t c
      exact h.act _ _ _ (Frame.send _ _ _ _) rfl
    · funext j t c bit
      exact h.act _ _ _ (Frame.answer _ _ _) rfl

end Agrees
end
end OwfCommit.CircuitModel
