import OwfCommit.Strings.Cut
import OwfCommit.Strings.LoopTurn
import OwfCommit.Opening.TerminalCircuit.Fields

/-! The controller reads the security parameter, the current exchange
and a framed copy of the selected index, earlier traffic and control.
Both histories are polynomially bounded on every admitted cut. -/
namespace OwfCommit.StringCommitment

open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmGrowth (Poly const self)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmJoin (digits fit size)
open WordAlgorithmHistory (History)
open WordAlgorithmSlice (joinBound)
open WordAlgorithmScan (project wrap)
open WordAlgorithmTrace (record body_cons)
open ArgumentImplementationFields (parameter transcript)
open ArgumentImplementationJobs (gateBytes unary_room)
open GateStream (unary)
open NPRowCodec (encodeTranscript)
open GraphWire (frame)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2200

variable {P : BitProtocol} {m : ℕ → ℕ} {A : Sender m}
    {X : Type} {n j : X → ℕ}

def dataOf (q : ∀ x, Cut P A (n x) (j x)) :=
  gateBytes n (fun x => (q x).t) (fun x => (q x).bytes)

structure Parsed (q : ∀ x, Cut P A (n x) (j x)) : Prop where
  fit : Fits n (dataOf q)
  security : Computes n (dataOf q) (digits n)
  index : Computes n (dataOf q) (digits fun i => (q i).i.val)
  prior : History n (dataOf q) (fun i => (q i).x.1)
  control : Computes n (dataOf q) (fun i => (q i).x.2)
  trace : History n (dataOf q) (fun i => (q i).t)
  present : ∀ i, n i ≤ (dataOf q i).length

private theorem traffic_length {d b : ℕ}
    (B : ∀ r t z, (P.reply d r t z).length ≤ b)
    {h : Transcript} (H : Traffic P A d h) :
    (record h).length ≤ 1 + h.length * (2 * A.cap d + 2 * b + 3) := by
  induction h with
  | nil => simp [record,WordAlgorithmTrace.body]
  | cons z h ih =>
    obtain ⟨L,r,t,e⟩ := H z List.mem_cons_self
    have R : z.2.length ≤ b := e.symm ▸ B r t z.1
    have I := ih (fun w hw => H w (List.mem_cons_of_mem _ hw))
    simp only [record,WordAlgorithmPair.pack_len,List.length_cons,body_cons,
      List.length_append,GraphWire.frame_length,Nat.succ_mul] at I ⊢
    omega

private theorem traffic_fits (ok : Public P) (a : Uniform A)
    {h : X → Transcript} (H : ∀ i, Traffic P A (n i) (h i))
    (L : Poly n (fun i => (h i).length)) : Fits n (fun i => record (h i)) := by
  obtain ⟨C,k,B⟩ := ok.bounded
  have K := (size (unary_room id) a.cap).restrict n
  have R := (const n C).mul (((self n).add (const n 1)).pow k)
  have D := (((const n 2).mul K).add ((const n 2).mul R)).add (const n 3)
  exact ((const n 1).add (L.mul D)).mono fun i => traffic_length (B (n i)) (H i)

private theorem packet_fits (ok : Public P) (a : Uniform A) (M : Generated m)
    (q : ∀ x, Cut P A (n x) (j x)) (bound : ∀ x, j x ≤ P.rounds (n x)) :
    Fits n (dataOf q) := by
  have I : Poly n (fun i => (q i).i.val) :=
    ((size (unary_room id) M).restrict n).mono fun i => (q i).i.isLt.le
  have D := (size (unary_room id) ok.rounds).restrict n
  have C : Fits n (fun i => (q i).x.2) :=
    ((size (unary_room id) a.cap).restrict n).mono fun i => (q i).past.2
  have prior := traffic_fits ok a (h := fun i => (q i).x.1) (fun i => (q i).past.1)
    ((I.mul D).mono fun i => (q i).len.le)
  have now := traffic_fits ok a (h := fun i => (q i).t) (fun i => (q i).now)
    (D.mono fun i => (q i).len_t.le.trans (bound i))
  have T := fits_of_computes (VerifierQueryBinary.transcript (t := fun i => (q i).t)
    now (identity _ _)) now
  have K : Fits n (fun i => (q i).bytes) :=
    joinBound (fit.mpr I) (joinBound prior C)
  have W := fits_of_computes (wrap K (identity _ _)) K
  simp only [Fits,dataOf,gateBytes,ArgumentImplementationCode.payload,List.length_append]
  exact ((unary_room n).add T).add W

theorem parse (ok : Public P) (a : Uniform A) (M : Generated m)
    (q : ∀ x, Cut P A (n x) (j x)) (bound : ∀ x, j x ≤ P.rounds (n x)) :
    Parsed q := by
  have F := packet_fits ok a M q bound
  have V : Computes n (dataOf q) (fun i =>
      unary (n i) ++ (encodeTranscript (q i).t ++ frame (q i).bytes)) :=
    (identity n (dataOf q)).output fun _ => List.append_assoc ..
  obtain ⟨N,R⟩ := parameter F V
  obtain ⟨T,W⟩ := transcript F R
  have B := (project (v := fun i => (q i).bytes) (w := fun _ => []) F
    (W.output fun _ => (List.append_nil _).symm)).1
  obtain ⟨I,S⟩ := WordAlgorithmSlice.split (u := digits fun i => (q i).i.val)
    (v := fun i => save (q i).x) (fits_of_computes B F)
  obtain ⟨H,C⟩ := unsave (x := fun i => (q i).x) F (B.seq S)
  refine ⟨F,N,B.seq I,H,C,TerminalCircuitFields.recordOf F T,?_⟩
  intro i
  simp only [dataOf,gateBytes,ArgumentImplementationCode.payload,unary,List.length_append,
    List.length_replicate]
  omega

end
end OwfCommit.StringCommitment
