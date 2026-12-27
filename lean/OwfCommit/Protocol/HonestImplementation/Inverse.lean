import OwfCommit.Protocol.HonestImplementation.Prefix

/-! Every successful parse consumes the canonical prefix. No extra bits are silently discarded. -/
namespace OwfCommit.HonestImplementationInverse

open TwoPhaseCommitment HonestOpening
open TreeOpeningCodec (unary transcript firstEncode treeEncode readFirst readSecond readRecord
  readExchange readTranscript parseChildren firstDecode secondDecode finish exchange)
open WordAlgorithmFrame (decompose read_all)
open GraphWire (readUnary parseFrame frame parseVector encodeVector)
open WordAlgorithmFields (unframe)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α : Type}

def Exact (parse : Message → Option (α × Message)) (enc : α → Message) : Prop :=
  ∀ {v w : Message} {a : α}, parse v = some (a,w) → v = enc a ++ w

theorem numeral : Exact readUnary unary := by
  intro v w n h
  rcases decompose v with e | ⟨t,e⟩
  · rw [e,read_all] at h
    contradiction
  · generalize WordAlgorithmFrame.leading v = k at e
    have f : v = unary k ++ t := by
      rw [e]
      simp [unary,WordAlgorithmPair.pack,StackProgramUnary.ones,List.append_assoc]
    rw [f,TreeOpeningCodec.unary_append] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact f

theorem pair : Exact readExchange exchange := by
  intro v w a h
  rw [readExchange] at h
  obtain ⟨⟨x,s⟩,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨y,t⟩,hy,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  rw [unframe hx,unframe hy,exchange,List.append_assoc]

theorem many {parse : Message → Option (α × Message)} {enc : α → Message}
    (ok : Exact parse enc) (n : ℕ) : Exact (parseVector parse n) (encodeVector enc) := by
  induction n with
  | zero =>
    intro v w a h
    exact (Prod.mk.inj (Option.some.inj h)).2
  | succ n ih =>
    intro v w a h
    rw [parseVector] at h
    obtain ⟨⟨x,s⟩,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨y,t⟩,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [ok hx,ih hy]
    simp [encodeVector]

theorem history : Exact readTranscript transcript := by
  intro v w a h
  rw [readTranscript] at h
  obtain ⟨⟨n,s⟩,hn,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨y,t⟩,hy,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  rw [numeral hn,many pair n hy]
  have canonical (l : Transcript) : transcript l = unary l.length ++ l.flatMap exchange := by
    rw [transcript,HonestImplementationPrefix.vector_eq,List.ofFn_get]
  rw [canonical,List.length_ofFn,HonestImplementationPrefix.vector_eq,List.append_assoc]

theorem node : Exact readRecord TreeOpeningCodec.record := by
  intro v w a h
  rw [readRecord] at h
  obtain ⟨⟨t,s⟩,ht,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨i,d⟩,hi,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨g,r⟩,hg,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨k,u⟩,hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  rw [history ht,unframe hi,unframe hg,numeral hk]
  simp only [TreeOpeningCodec.record,List.append_assoc]

theorem group {n : ℕ} {p : Fin n → Message → Option (α × Message)}
    {g : α → Message} (ok : ∀ i, Exact (p i) g) :
    Exact (parseChildren n p) (fun v => encodeVector id fun i => g (v i)) := by
  induction n with
  | zero =>
    intro v w a h
    exact (Prod.mk.inj (Option.some.inj h)).2
  | succ n ih =>
    intro v w a h
    rw [parseChildren] at h
    obtain ⟨⟨x,s⟩,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨y,t⟩,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [ok 0 hx,ih (p := Fin.tail p) (fun i => ok i.succ) hy]
    simp [encodeVector,Fin.tail_def]

theorem first (n : ℕ) : Exact (readFirst n) firstEncode := by
  induction n with
  | zero =>
    intro v w a h
    rw [readFirst] at h
    contradiction
  | succ n ih =>
    intro v w a h
    rcases v with _|⟨(_|_),v⟩
    · contradiction
    · rw [readFirst] at h
      obtain ⟨⟨p,s⟩,hp,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨y,t⟩,hy,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [node hp,unframe hy,firstEncode,List.cons_append,List.append_assoc]
    · rw [readFirst] at h
      obtain ⟨⟨p,s⟩,hp,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k,r⟩,hk,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨y,t⟩,hy,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [node hp,numeral hk,group (n := k) (p := fun _ => readFirst n) (fun _ => ih) hy]
      simp only [firstEncode,List.cons_append,List.append_assoc]

theorem second (f : FirstTree) : Exact (readSecond f) treeEncode := by
  induction f with
  | leaf p y =>
    intro v w a h
    rw [readSecond] at h
    obtain ⟨⟨q,s⟩,hq,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨x,t⟩,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [node hq,unframe hx,treeEncode,List.append_assoc]
  | parent p k sub ih =>
    intro v w a h
    rw [readSecond] at h
    obtain ⟨⟨q,s⟩,hq,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨y,t⟩,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [node hq,group (p := fun i => readSecond (sub i)) ih hy,treeEncode,List.append_assoc]

theorem done {p : Message → Option (α × Message)} {g : α → Message} (ok : Exact p g)
    {v : Message} {a : α} (h : finish (p v) = some a) : v = g a := by
  cases e : p v with
  | none => simp [e,finish] at h
  | some pair =>
    obtain ⟨x,(_|⟨b,s⟩)⟩ := pair
    · have hx : x = a := Option.some.inj (by simpa only [e,finish] using h)
      subst x
      simpa only [List.append_nil] using ok e
    · simp [e,finish] at h

theorem first_iff {v : Message} {f : FirstTree} :
    firstDecode v = some f ↔ v = firstEncode f :=
  ⟨fun h => done (first v.length) h,fun e => e.symm ▸ TreeOpeningCodec.firstDecode_encode f⟩

theorem second_iff {v : Message} {f : FirstTree} {t : Tree} :
    secondDecode f v = some t ↔ FirstTree.ofTree t = f ∧ v = treeEncode t := by
  constructor
  · intro h
    exact ⟨TreeOpeningCodec.secondDecode_projection h,done (second f) h⟩
  · rintro ⟨rfl,rfl⟩
    exact TreeOpeningCodec.secondDecode_ofTree _

end OwfCommit.HonestImplementationInverse
