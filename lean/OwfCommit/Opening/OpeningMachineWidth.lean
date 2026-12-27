import OwfCommit.Opening.OpeningMachine

/-! Bound the serialized data crossing a measured opening sender call
using the existing graph row and transcript widths. -/
namespace OwfCommit.OpeningMachineWidth

open ClassicalInteraction HamiltonianProtocol OpeningLiveSend NPRowCodec
open NPStreamSource (Frame)
open HonestArgumentCost (Polynomial)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.SharedOpeningProgram.Query.edgeWord from OwfCommit.Model.SharedOpeningProgram
open private OwfCommit.OpeningLiveSend.edgeList from OwfCommit.Opening.OpeningLiveSend
open private OwfCommit.SenderMachine.Query.payload from OwfCommit.Model.SenderMachine

private theorem natural_length (j : ℕ) : (encodeNat j).length ≤ 2*(j+1)+1 := by
  have width : Nat.clog 2 (j+1) ≤ j+1 := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide)).le
  rw [encodeNat_length]
  omega

private theorem edge_length {h : ℕ} (e : Edge h) :
    (OwfCommit.SharedOpeningProgram.Query.edgeWord e).length ≤ 4*(h+1)+2 := by
  have left := natural_length e.val.1.val
  have right := natural_length e.val.2.val
  simp only [OwfCommit.SharedOpeningProgram.Query.edgeWord,List.length_append]
  have hl := e.val.1.isLt
  have hr := e.val.2.isLt
  omega

private theorem edges_length {h : ℕ} (edges : List (Edge h)) :
    (OwfCommit.OpeningLiveSend.edgeList edges).length ≤ edges.length * (4*(h+1)+2) := by
  induction edges with
  | nil => simp [OwfCommit.OpeningLiveSend.edgeList]
  | cons e es ih =>
    simp only [OwfCommit.OpeningLiveSend.edgeList,List.flatMap_cons,List.length_append,List.length_cons]
    change (OwfCommit.SharedOpeningProgram.Query.edgeWord e).length +
      (OwfCommit.OpeningLiveSend.edgeList es).length ≤ (es.length+1)*(4*(h+1)+2)
    rw [Nat.succ_mul es.length]
    exact (Nat.add_le_add (edge_length e) ih).trans_eq (Nat.add_comm _ _)

def row (d : ℕ) (f : Frame Message) : NPReachableRows.Row Message :=
  ⟨f.statement,f.graph,f.repetition,f.earlier,f.control,d⟩

/-- The selected edge and remaining edges add a bounded list of pairs of
binary vertex addresses to the saved graph row. -/
def frameLimit (n rowBits vertices remaining : ℕ) : ℕ :=
  n+4+rowBits+(remaining+1)*(4*(vertices+1)+2)+(2*(remaining+1)+1)

theorem frame_length (n d : ℕ) (f : Frame Message) {rowBits vertices remaining : ℕ}
    (fit : (NPRowCodec.encode SharedOpening.controlCodec (row d f)).length ≤ rowBits)
    (graph : f.graph.vertices ≤ vertices) (suffix : f.remaining.length ≤ remaining) :
    (OpeningLiveSend.encode n d f).length ≤ frameLimit n rowBits vertices remaining := by
  let header := (NPRowCodec.encode SharedOpening.controlCodec (row d f)).length
  let edge := (OwfCommit.SharedOpeningProgram.Query.edgeWord f.edge).length
  let tail := (OwfCommit.OpeningLiveSend.edgeList f.remaining).length
  have remainders := natural_length f.remaining.length
  have selected := edge_length f.edge
  have rest := edges_length f.remaining
  have edgeTotal : edge+tail ≤ (remaining+1)*(4*(vertices+1)+2) := by
    change edge ≤ 4*(f.graph.vertices+1)+2 at selected
    change tail ≤ f.remaining.length * (4*(f.graph.vertices+1)+2) at rest
    have bound : 4*(f.graph.vertices+1)+2 ≤ 4*(vertices+1)+2 := by omega
    rw [Nat.add_comm edge tail]
    calc
      _ ≤ f.remaining.length*(4*(f.graph.vertices+1)+2)+(4*(f.graph.vertices+1)+2) :=
        Nat.add_le_add rest selected
      _ = (f.remaining.length+1)*(4*(f.graph.vertices+1)+2) := (Nat.succ_mul _ _).symm
      _ ≤ _ := Nat.mul_le_mul (Nat.succ_le_succ suffix) bound
  have size : (OpeningLiveSend.encode n d f).length =
      n+4+header+edge+tail+(encodeNat f.remaining.length).length := by
    have empty : (encodeTranscript []).length = 1 := rfl
    simp only [OpeningLiveSend.encode,graphQuery,SharedOpeningProgram.Query.encode,
      List.length_append,List.length_cons,GateStream.unary,List.length_replicate,List.length_nil,
      empty,header,row,edge,tail]
    omega
  rw [size,frameLimit]
  change header ≤ rowBits at fit
  omega

def requestLimit (n round transcript frame : ℕ) : ℕ :=
  n+5+(2*(round+1)+1)+transcript+2*frame

theorem request_length (n j : ℕ) (t : Transcript) (c : Message)
    {round transcript frame : ℕ} (clock : j ≤ round) (history : (encodeTranscript t).length ≤ transcript)
    (control : c.length ≤ frame) :
    (SenderMachine.Query.send n j t c).encode.length ≤ requestLimit n round transcript frame := by
  have count := natural_length j
  simp only [SenderMachine.Query.encode,OwfCommit.SenderMachine.Query.payload,List.length_append,
    List.length_cons,GateStream.unary,List.length_replicate,List.length_nil,
    GraphWire.frame_length,requestLimit]
  omega

open private OwfCommit.NPUniformCosts.poly_const OwfCommit.NPUniformCosts.poly_add
  OwfCommit.NPUniformCosts.poly_mul from OwfCommit.Arguments.Provers.UniformCosts

local notation "const" => OwfCommit.NPUniformCosts.poly_const
local notation "add" => OwfCommit.NPUniformCosts.poly_add
local notation "mul" => OwfCommit.NPUniformCosts.poly_mul

private theorem length_polynomial : Polynomial id := ⟨1,1,fun n => by simp⟩

theorem frameLimit_polynomial {r v k : ℕ → ℕ} (hr : Polynomial r) (hv : Polynomial v)
    (hk : Polynomial k) : Polynomial (fun n => frameLimit n (r n) (v n) (k n)) :=
  add (add (add (add length_polynomial (const 4)) hr)
    (mul (add hk (const 1)) (add (mul (const 4) (add hv (const 1))) (const 2))))
    (add (mul (const 2) (add hk (const 1))) (const 1))

theorem requestLimit_polynomial {j t c : ℕ → ℕ} (hj : Polynomial j) (ht : Polynomial t)
    (hc : Polynomial c) : Polynomial (fun n => requestLimit n (j n) (t n) (c n)) :=
  add (add (add (add length_polynomial (const 5)) (add (mul (const 2) (add hj (const 1))) (const 1))) ht)
    (mul (const 2) hc)

end OwfCommit.OpeningMachineWidth
