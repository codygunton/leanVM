module

public import Bridge.ProverAsm.Statement.Runtime.ThreadRun
public import ProverAsm.Runtime.X64.Hrk.Kit
public import ProverX64V3Clmul.Runtime.Common
public import Elf.X64.Sym.WalkIn
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.Cfg.Step1

/-!
# A new thread's run, cut by cut

A thread's start is proved as a chain of short segments: after each walk, each library call and each atomic access the
segment is cut, and the other threads may run. `Ok M K c` is what holds at every cut: the thread owns the bytes `M`,
the runtime is in place, the read-only bytes are as at the creation, and `K` holds of the shared words. It also holds
what the run has done since the creation (`Since`), as long as no other thread runs (`solo`): so one proof gives both
halves of `ThreadMeets`.

- `Ok.adv`: `Ok` after a stretch of the thread's own code or a library call (`Adv`);
- `Ok.turn`: `Ok` after the other threads ran;
- `Ok.cut`: a run to a cut, then the rest; `Ok.walk` (a walk), `Ok.lib` (a library call), `Ok.atomic` (an atomic access)
  are its instances.
-/

namespace ProverAsm.Runtime.Worker

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome isNone_of_kept)
open ProverAsm.Runtime.Hrk (inRange_at not_inRange_of_apart)

@[expose] public section

/-- No byte. -/
def noByte (_ : BitVec 64) : Prop := False

/-- **The live blocks `l'` are `l` without the blocks given back**, whose bytes are `fr`. -/
def Freed (fr : BitVec 64 → Prop) (l l' : List (BitVec 64 × Nat)) : Prop :=
  ∃ L : List (BitVec 64 × Nat), (∀ b ∈ L, b ∈ l) ∧ l' = L.foldl (fun l b ↦ l.erase b) l ∧ ∀ q, fr q ↔ InWords L q

/-- What a run did from `σ1` and `d1` to `σ` and `d`, for a thread that first owned `M0` and now owns `M`, the shared
words `A`. -/
structure Since (M0 M A : BitVec 64 → Prop) (σ1 σ : RtState) (d1 d : DataMem) : Prop where
  kept : Kept d1 d
  own : ∀ q, σ.own q → σ1.own q ∨ (d1.get? q).isNone ∨ (M0 q ∧ ¬ M q)
  freed : Freed (fun q ↦ M0 q ∧ ¬ M q) σ1.live σ.live
  same : SameOutside d1 d fun q ↦ σ1.own q ∨ (d1.get? q).isNone ∨ M0 q ∨ A q
  thrs : SameThreads σ1 σ
  hole : ∀ q, InHole q → (d1.get? q).isNone → (d.get? q).isNone

section
variable {X : Type}

/-- **The setting of a start**: what the others do between two segments (`I`) respects the hand; the thread's first
bytes `M0`, the read-only bytes and the shared words are apart; no byte of the thread is in a GOT slot, and none it may
read is `__tls_get_addr`'s; a segment that leaves the shared words alone keeps the hand's guarantee; `DTORS` is one of
them; and a call of the library may start from every state of the runtime. -/
structure Setting [Kraken.Labels] (rt : Runtime) (Pk : PthreadKeys) (H : Hand X) (I : OneThread X → OneThread X → Prop)
    (M0 : BitVec 64 → Prop) : Prop where
  others : ∀ c c', RtAt rt c.rt c.st.data.dmem → I c c' → Others rt Pk H c c'
  ro : ∀ q, M0 q → ¬ H.ro q ∧ ¬ H.atom q
  atom : ∀ q, H.ro q → ¬ H.atom q
  got : ∀ q, M0 q → GotApart q 1
  slot : ∀ q, H.ro q → ¬ TlsSlot q
  guar : ∀ d d', (∀ q, H.atom q → d'.get? q = d.get? q) → H.guar d d'
  dtors : ∀ i < 8, H.atom (addrOf dtorsKeyLabel + BitVec.ofNat 64 i)
  pre : ∀ σ, rt.pre σ

/-- Nothing asked of the cuts. -/
def Any (_ : X) (_ : DataMem) : Prop := True

/-- **What a thread knows of the shared words**: `K` gives what `J` asks of every cut, holds however the others act on
them, reads nothing else, and makes them data memory. -/
structure Stable (H : Hand X) (J K : X → DataMem → Prop) : Prop where
  seen : ∀ x d, K x d → J x d
  rely : ∀ x d x' d', K x d → H.rely x d x' d' → K x' d'
  own : ∀ x d d', K x d → (∀ q, H.atom q → d'.get? q = d.get? q) → K x d'
  mapped : ∀ x d q, K x d → H.atom q → (d.get? q).isSome

/-- **What holds at every cut** of a start from the runtime `σ1` and the memory `d1`. `held`: a block that was live at
the start and holds a byte that the thread uses is still live. -/
structure Ok [Kraken.Labels] (rt : Runtime) (Pk : PthreadKeys) (H : Hand X) (I : OneThread X → OneThread X → Prop)
    (M0 : BitVec 64 → Prop) (σ1 : RtState) (d1 : DataMem) (M : BitVec 64 → Prop) (K : X → DataMem → Prop)
    (c : OneThread X) : Prop where
  sub : ∀ q, M q → M0 q
  mine : ∀ q, c.mine q ↔ M q
  rt : RtAt rt c.rt c.st.data.dmem
  mem : ∀ q, M q ∨ H.ro q ∨ H.atom q → (c.st.data.dmem.get? q).isSome ∧ ¬ c.rt.own q
  ro : ∀ q, H.ro q → c.st.data.dmem.get? q = d1.get? q
  know : K c.aux c.st.data.dmem
  df : c.st.data.df = false
  solo : (∀ c c', I c c' → c' = c) → c.aux = H.x0 ∧ Since M0 M H.atom σ1 c.rt d1 c.st.data.dmem
  held : ∀ b ∈ σ1.live, (∃ q, InRange b.1 b.2 q ∧ (M q ∨ H.ro q ∨ H.atom q)) → b ∈ c.rt.live
  keys : ∀ n, c.keys n → Pk.Live c.rt c.st.data.dmem n
  wrote : ∀ q, c.wrote q → M0 q ∨ H.atom q

/-- **A stretch of a segment** from `c` to the state `s` with the runtime at `σ'`: it wrote `W`, and gave back `fr`. -/
structure Adv [Kraken.Labels] (rt : Runtime) (W fr : BitVec 64 → Prop) (c : OneThread X) (s : MachineState)
    (σ' : RtState) : Prop where
  rt : RtAt rt σ' s.data.dmem
  kept : Kept c.st.data.dmem s.data.dmem
  same : SameOutside c.st.data.dmem s.data.dmem
    fun q ↦ c.rt.own q ∨ (c.st.data.dmem.get? q).isNone ∨ W q
  own : ∀ q, σ'.own q → c.rt.own q ∨ (c.st.data.dmem.get? q).isNone ∨ fr q
  freed : Freed fr c.rt.live σ'.live
  hole : ∀ q, InHole q → (c.st.data.dmem.get? q).isNone → (s.data.dmem.get? q).isNone
  df : s.data.df = false
  thrs : SameThreads c.rt σ'

/-- The thread at `c'` is where `s` left it, the others having run: its registers and its own bytes `M` are `s`'s. -/
structure After (M : BitVec 64 → Prop) (s : MachineState) (c' : OneThread X) : Prop where
  st : c'.st = ⟨{ s.data with dmem := c'.st.data.dmem }, s.pc⟩
  mem : ∀ q, M q → c'.st.data.dmem.get? q = s.data.dmem.get? q

/-- **The thread runs from `c`, segment by segment, to a cut where `Post` holds**, and at EVERY cut on the
way, the others having run, `J` holds: `ThreadRun` with any end (`Runs.run`). -/
def Runs [Host] (rt : Runtime) (Pk : PthreadKeys) (tb : BitVec 64) (H : Hand X)
    (I : OneThread X → OneThread X → Prop) (J : X → DataMem → Prop) (Post : OneThread X → Prop) (c : OneThread X) :
    Prop :=
  Eventually (fun c post ↦ ∃ F, ThreadSeg rt Pk tb H I F c fun c' ↦ J c'.aux c'.st.data.dmem ∧ post c') Post c

/-- The same with at least one segment: what a cut of a loop has to show. -/
def Turn [Host] (rt : Runtime) (Pk : PthreadKeys) (tb : BitVec 64) (H : Hand X)
    (I : OneThread X → OneThread X → Prop) (J : X → DataMem → Prop) (Post : OneThread X → Prop) (c : OneThread X) :
    Prop :=
  ∃ F, ThreadSeg rt Pk tb H I F c fun c' ↦ J c'.aux c'.st.data.dmem ∧ Runs rt Pk tb H I J Post c'

/-- What a library call `l` returns, in the common part of `ThreadCallIn` and `RtCallIn`: it wrote `W`. -/
def LibPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (W : BitVec 64 → Prop)
    (Q : MachineData → MachineData → Prop) (m m' : MachineData) : Prop :=
  (∃ σ', RtPost rt S σ σ' W m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live) ∧ HoleKept m m' ∧ Q m m' ∧ m'.df = false

/-- What a pthread call returns (`ThreadCallIn`): `LibPost`, with what the call says of the runtime's states. -/
def CallPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (W : BitVec 64 → Prop)
    (Post : RtState → RtState → MachineData → MachineData → Prop) (m m' : MachineData) : Prop :=
  (∃ σ', RtPost rt S σ σ' W m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ Post σ σ' m m') ∧ HoleKept m m' ∧ m'.df = false

/-- A leaf's writes are in writable regions, within their sizes. -/
def writesOk (S : SState) : Bool :=
  S.mem.all fun w ↦ !S.roRegions.contains w.r && (S.regions[w.r]?).any fun n ↦ decide (w.off + w.n ≤ n)

end

end

public section

/-! ## The blocks given back -/

section
variable {f g h : BitVec 64 → Prop} {l l' l'' : List (BitVec 64 × Nat)}

theorem Freed.none (hf : ∀ q, ¬ f q) : Freed f l l :=
  ⟨[], fun _ hb ↦ absurd hb List.not_mem_nil, rfl, fun q ↦
    ⟨fun hq ↦ absurd hq (hf q), fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil⟩⟩

theorem mem_of_erased : ∀ (L l : List (BitVec 64 × Nat)) {b : BitVec 64 × Nat},
    b ∈ L.foldl (fun l b ↦ l.erase b) l → b ∈ l
  | [], _, _, h => h
  | _ :: L, _, _, h => List.mem_of_mem_erase (mem_of_erased L _ h)

theorem mem_erased : ∀ (L l : List (BitVec 64 × Nat)) {b : BitVec 64 × Nat}, b ∈ l → b ∉ L →
    b ∈ L.foldl (fun l b ↦ l.erase b) l
  | [], _, _, h, _ => h
  | _ :: L, _, _, h, hn => mem_erased L _
      ((List.mem_erase_of_ne fun he ↦ hn (by rw [he]; exact List.mem_cons_self ..)).mpr h) fun h' ↦ hn
      (List.mem_cons_of_mem _ h')

/-- A block is still live, or its bytes were given back. -/
theorem Freed.live (hf : Freed f l l') (b : BitVec 64 × Nat) (hb : b ∈ l) : b ∈ l' ∨ ∀ q, InRange b.1 b.2 q → f q := by
  obtain ⟨L, -, rfl, h3⟩ := hf
  by_cases hL : b ∈ L
  · exact .inr fun q hq ↦ (h3 q).mpr ⟨b, hL, hq⟩
  · exact .inl (mem_erased L l hb hL)

theorem Freed.trans (h1 : Freed f l l') (h2 : Freed g l' l'') (hh : ∀ q, h q ↔ f q ∨ g q) : Freed h l l'' := by
  obtain ⟨L, a1, rfl, a3⟩ := h1
  obtain ⟨L', b1, rfl, b3⟩ := h2
  refine ⟨L ++ L', fun b hb ↦ (List.mem_append.mp hb).elim (a1 b) fun hb ↦ mem_of_erased L l (b1 b hb),
    List.foldl_append.symm, fun q ↦ ?_⟩
  rw [hh, a3, b3]
  exact ⟨fun hq ↦ hq.elim (fun ⟨b, hb, hq⟩ ↦ ⟨b, List.mem_append_left _ hb, hq⟩)
    fun ⟨b, hb, hq⟩ ↦ ⟨b, List.mem_append_right _ hb, hq⟩,
    fun ⟨b, hb, hq⟩ ↦ (List.mem_append.mp hb).imp (fun hb ↦ ⟨b, hb, hq⟩) fun hb ↦ ⟨b, hb, hq⟩⟩

theorem erased_rep {a : BitVec 64 × Nat} : ∀ (L l : List (BitVec 64 × Nat)), (∀ b ∈ L, b = a) → a ∉ l →
    L.foldl (fun l b ↦ l.erase b) l = l
  | [], _, _, _ => rfl
  | b :: L, l, h, hn => by
    rw [List.foldl_cons, h b (List.mem_cons_self ..), List.erase_of_not_mem hn]
    exact erased_rep L l (fun b hb ↦ h b (List.mem_cons_of_mem _ hb)) hn

/-- **One block was given back**: its bytes are those given back, and the live blocks are apart. -/
theorem Freed.one {a : BitVec 64} {n : Nat} (hf : Freed f l l') (he : ∀ q, f q ↔ InRange a n q) (ha : (a, n) ∈ l)
    (hl : ∀ b ∈ l, NoWrap b.1 b.2 ∧ 0 < b.2) (hp : l.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) :
    l' = l.erase (a, n) := by
  obtain ⟨L, h1, rfl, h3⟩ := hf
  have hL : ∀ b ∈ L, b = (a, n) := fun b hb ↦ Classical.byContradiction fun hne ↦ by
    have hb' := h1 b hb
    have hap : Apart b.1 b.2 a n := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb'
      obtain ⟨j, hj, hx⟩ := List.getElem_of_mem ha
      have hd := List.pairwise_iff_getElem.mp hp
      have hx1 : l[j].1 = a := congrArg Prod.fst hx
      have hx2 : l[j].2 = n := congrArg Prod.snd hx
      rw [← hx1, ← hx2]
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact hd i j hi hj h
      · subst h
        exact absurd hx hne
      · exact Or.symm (hd j i hj hi h)
    have hin := inRange_at (hl b hb').1 (hl b hb').2
    exact not_inRange_of_apart (hl b hb').1 (hl _ ha).1 hap hin ((he _).mp ((h3 _).mpr ⟨b, hb, hin⟩))
  have hnd : l.Nodup := hp.imp_of_mem fun {b c} hb _ hap hbc ↦ by
    subst hbc
    have := (hl b hb).2
    unfold Apart at hap
    omega
  have h0 : InRange a n (a + BitVec.ofNat 64 0) := inRange_at (hl _ ha).1 (hl _ ha).2
  obtain ⟨b, hb, -⟩ := (h3 _).mp ((he _).mpr h0)
  cases L with
  | nil => exact absurd hb List.not_mem_nil
  | cons c L =>
    rw [List.foldl_cons, hL c (List.mem_cons_self ..)]
    exact erased_rep L _ (fun b hb ↦ hL b (List.mem_cons_of_mem _ hb)) hnd.not_mem_erase

end

section
variable {X : Type} [Kraken.Labels] {rt : Runtime} {Pk : PthreadKeys} {H : Hand X}
  {I : OneThread X → OneThread X → Prop}
  {J : X → DataMem → Prop}
  {M0 M M' W fr : BitVec 64 → Prop} {σ1 σ' : RtState} {d1 : DataMem} {K K' : X → DataMem → Prop} {c c' : OneThread X}
  {s : MachineState}

omit [Kraken.Labels] in
theorem After.pc (h : After M s c') : c'.st.pc = s.pc := by rw [h.st]

omit [Kraken.Labels] in
theorem After.regs (h : After M s c') : c'.st.data.regs = s.data.regs := by
  have := congrArg (fun x : MachineState ↦ x.data.regs) h.st
  exact this

omit [Kraken.Labels] in
theorem After.word (h : After M s c') {a : BitVec 64} {n v : Nat} (hw : WordAt s.data.dmem a n v)
    (hM : ∀ i < n, M (a + BitVec.ofNat 64 i)) : WordAt c'.st.data.dmem a n v :=
  hw.of_agree fun i hi ↦ h.mem _ (hM i hi)

omit [Kraken.Labels] in
theorem Since.refl {A : BitVec 64 → Prop} {σ : RtState} {d : DataMem} : Since M0 M0 A σ σ d d :=
  ⟨fun _ h ↦ h, fun _ h ↦ .inl h, .none fun _ h ↦ h.2 h.1, fun _ _ ↦ rfl, ⟨rfl, rfl⟩, fun _ _ h ↦ h⟩

/-- A stretch keeps every block but those given back. -/
theorem Adv.live (h : Adv rt W fr c s σ') (b : BitVec 64 × Nat) (hb : b ∈ c.rt.live) :
    b ∈ σ'.live ∨ ∀ q, InRange b.1 b.2 q → fr q := h.freed.live b hb

/-- A byte the thread counts on that a stretch did not write. -/
theorem Ok.get_eq (h : Ok rt Pk H I M0 σ1 d1 M K c) (ha : Adv rt W fr c s σ') {q : BitVec 64}
    (hq : M q ∨ H.ro q ∨ H.atom q) (hW : ¬ W q) : s.data.dmem.get? q = c.st.data.dmem.get? q :=
  ha.same q fun h' ↦ h'.elim (h.mem q hq).2 fun h' ↦ h'.elim (not_isNone_of_isSome (h.mem q hq).1) hW

/-- **`Ok` after a stretch**. -/
theorem Ok.adv (hs : Setting rt Pk H I M0) (h : Ok rt Pk H I M0 σ1 d1 M K c) (ha : Adv rt W fr c s σ')
    (hW : ∀ q, W q → M q ∨ H.atom q) (hfr : ∀ q, fr q → M q) (hM : ∀ q, M' q ↔ M q ∧ ¬ fr q)
    (hK : K' c.aux s.data.dmem) {ks : Nat → Prop} (hks : ∀ n, ks n → Pk.Live σ' s.data.dmem n) :
    Ok rt Pk H I M0 σ1 d1 M' K' ⟨s, σ', fun q ↦ c.mine q ∧ ¬ fr q, c.aux, ks, fun q ↦ c.wrote q ∨
      ((c.st.data.dmem.get? q).isSome ∧ ¬ c.rt.own q ∧ s.data.dmem.get? q ≠ c.st.data.dmem.get? q)⟩ where
  keys := hks
  wrote q hq := hq.elim (h.wrote q) fun ⟨h1, h2, h3⟩ ↦ Classical.byContradiction fun h4 ↦ h3 (ha.same q fun h5 ↦ by
    rcases h5 with h5 | h5 | h5
    · exact h2 h5
    · exact not_isNone_of_isSome h1 h5
    · exact h4 ((hW q h5).imp (h.sub q) id))
  sub q hq := h.sub q ((hM q).mp hq).1
  mine q := by rw [hM q]; exact and_congr (h.mine q) .rfl
  rt := ha.rt
  mem q hq := by
    have hq' : M q ∨ H.ro q ∨ H.atom q := hq.imp (fun h ↦ ((hM q).mp h).1) id
    refine ⟨ha.kept q (h.mem q hq').1, fun ho ↦ ?_⟩
    rcases ha.own q ho with h1 | h1 | h1
    · exact (h.mem q hq').2 h1
    · exact not_isNone_of_isSome (h.mem q hq').1 h1
    · have h2 := hs.ro q (h.sub q (hfr q h1))
      rcases hq with h3 | h3 | h3
      · exact ((hM q).mp h3).2 h1
      · exact h2.1 h3
      · exact h2.2 h3
  ro q hq := by
    refine (h.get_eq ha (.inr (.inl hq)) fun h1 ↦ ?_).trans (h.ro q hq)
    rcases hW q h1 with h2 | h2
    · exact (hs.ro q (h.sub q h2)).1 hq
    · exact hs.atom q hq h2
  know := hK
  df := ha.df
  solo hsolo := by
    obtain ⟨hx, hi⟩ := h.solo hsolo
    have hfr' : ∀ q, fr q → M0 q ∧ ¬ M' q := fun q hq ↦ ⟨h.sub q (hfr q hq), fun h' ↦ ((hM q).mp h').2 hq⟩
    have hM' : ∀ q, M0 q ∧ ¬ M q → M0 q ∧ ¬ M' q := fun q hq ↦ ⟨hq.1, fun h' ↦ hq.2 ((hM q).mp h').1⟩
    refine ⟨hx, fun q hq ↦ ha.kept q (hi.kept q hq), fun q hq ↦ ?_, hi.freed.trans ha.freed fun q ↦ ?_, fun q hq ↦ ?_,
      hi.thrs.trans ha.thrs, fun q hq hn ↦ ha.hole q hq (hi.hole q hq hn)⟩
    · rcases ha.own q hq with h1 | h1 | h1
      · exact (hi.own q h1).imp id (.imp id (hM' q))
      · exact .inr (.inl (isNone_of_kept hi.kept h1))
      · exact .inr (.inr (hfr' q h1))
    · refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1.elim (hM' q) (hfr' q)⟩
      by_cases h2 : M q
      · exact .inr (Classical.byContradiction fun h3 ↦ h1.2 ((hM q).mpr ⟨h2, h3⟩))
      · exact .inl ⟨h1.1, h2⟩
    · refine (ha.same q fun h1 ↦ hq ?_).trans (hi.same q hq)
      rcases h1 with h1 | h1 | h1
      · rcases hi.own q h1 with h2 | h2 | h2
        · exact .inl h2
        · exact .inr (.inl h2)
        · exact .inr (.inr (.inl h2.1))
      · exact .inr (.inl (isNone_of_kept hi.kept h1))
      · exact .inr (.inr ((hW q h1).imp (h.sub q) id))
  held b hb := fun ⟨q, hq, hu⟩ ↦ by
    rcases ha.live b (h.held b hb ⟨q, hq, hu.imp (fun h ↦ ((hM q).mp h).1) id⟩) with h1 | h1
    · exact h1
    · have h2 := hs.ro q (h.sub q (hfr q (h1 q hq)))
      rcases hu with h3 | h3 | h3
      · exact absurd (h1 q hq) ((hM q).mp h3).2
      · exact absurd h3 h2.1
      · exact absurd h3 h2.2

/-- **`Ok` after the others ran.** -/
theorem Ok.turn (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c) (hi : I c c') :
    Ok rt Pk H I M0 σ1 d1 M K c' ∧ After M c.st c' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h8, h8w, h9⟩ := hs.others c c' h.rt hi
  have hk := hK.rely _ _ _ _ h.know h5
  have hu : ∀ q, M q ∨ H.ro q ∨ H.atom q → c.Uses H q := fun q hq ↦ hq.imp (h.mine q).mpr id
  have hro : ∀ q, M q ∨ H.ro q → c'.st.data.dmem.get? q = c.st.data.dmem.get? q :=
    fun q hq ↦ h4 q (hq.imp (h.mine q).mpr id)
  refine ⟨⟨h.sub, fun q ↦ by rw [h2]; exact h.mine q, h3, fun q hq ↦ ⟨?_, h6 q (hu q hq) (h.mem q hq).2⟩,
    fun q hq ↦ (hro q (.inr hq)).trans (h.ro q hq), hk, ?_, fun hsolo ↦ ?_,
    fun b hb ⟨q, hq, hu'⟩ ↦ h7 b (h.held b hb ⟨q, hq, hu'⟩) ⟨q, hq, hu q hu'⟩,
    fun n hn ↦ h9 n (h8 ▸ hn) (h.keys n (h8 ▸ hn)), fun q hq ↦ h.wrote q (h8w ▸ hq)⟩, h1, fun q hq ↦ hro q (.inl hq)⟩
  · rcases hq with hq | hq | hq
    · rw [hro q (.inl hq)]; exact (h.mem q (.inl hq)).1
    · rw [hro q (.inr hq)]; exact (h.mem q (.inr (.inl hq))).1
    · exact hK.mapped _ _ q hk hq
  · rw [h1]; exact h.df
  · have := hsolo c c' hi
    subst this
    exact h.solo hsolo

/-- What a stretch changed, but the runtime's memory: the thread's own bytes and the shared words. -/
theorem Ok.changed (h : Ok rt Pk H I M0 σ1 d1 M K c) (ha : Adv rt W fr c s σ') (hW : ∀ q, W q → M q ∨ H.atom q)
    (q : BitVec 64) (h1 : (c.st.data.dmem.get? q).isSome) (h2 : ¬ c.rt.own q)
    (h3 : s.data.dmem.get? q ≠ c.st.data.dmem.get? q) : c.mine q ∨ H.atom q :=
  Classical.byContradiction fun h4 ↦ h3 (ha.same q fun h5 ↦ by
    rcases h5 with h5 | h5 | h5
    · exact h2 h5
    · exact not_isNone_of_isSome h1 h5
    · exact h4 ((hW q h5).imp (h.mine q).mpr id))

/-- The thread's keys, the others having run. -/
theorem Ok.turn_keys (hs : Setting rt Pk H I M0) (hr : RtAt rt c.rt c.st.data.dmem) (hi : I c c') :
    c'.keys = c.keys :=
  (hs.others c c' hr hi).2.2.2.2.2.2.2.2.1

/-- The keys that the thread made, when it wrote no byte of the runtime's. -/
theorem Ok.keys_same (h : Ok rt Pk H I M0 σ1 d1 M K c) (hW : ∀ q, W q → M q ∨ H.atom q)
    (hw : SameOutside c.st.data.dmem s.data.dmem W) (n : Nat) (hn : c.keys n) :
    Pk.Live c.rt s.data.dmem n ∧ (c.keys n ∨ ¬ Pk.Live c.rt c.st.data.dmem n) :=
  ⟨Pk.frame _ _ _ _ (h.keys n hn) fun q hq ↦ hw q fun h' ↦ (h.mem q ((hW q h').imp id .inr)).2 hq, .inl hn⟩

/-- The thread's own writes `W`. -/
theorem Ok.adv_writes (h : Ok rt Pk H I M0 σ1 d1 M K c)
    (hW : ∀ q, W q → M q ∨ H.atom q) (hg : ∀ q, W q → GotApart q 1) (hk : Kept c.st.data.dmem s.data.dmem)
    (hw : SameOutside c.st.data.dmem s.data.dmem W) (hdf : s.data.df = false) : Adv rt W noByte c s c.rt := by
  have hm : ∀ q, W q → M q ∨ H.ro q ∨ H.atom q := fun q hq ↦ (hW q hq).imp id .inr
  refine ⟨⟨rt.inv_frame _ _ _ h.rt.1 fun p hp ↦ hw p fun h' ↦ (h.mem p (hm p h')).2 hp, LiveApart.of_kept h.rt.2.1 hk,
    GotSlots.of_sameOutside h.rt.2.2 hw fun l hl i hi h' ↦ hg _ h' l hl i hi ?_⟩, hk,
    fun q hq ↦ hw q fun h' ↦ hq (.inr (.inr h')), fun q hq ↦ .inl hq, .none fun _ h ↦ h, fun q _ hn ↦ ?_, hdf, ⟨rfl,
    rfl⟩⟩
  · simp [InRange]
  · rw [hw q fun h' ↦ not_isNone_of_isSome (h.mem q (hm q h')).1 hn]
    exact hn

/-- A library call's return. -/
theorem Ok.adv_call {S : Nat} (hst : ∀ q, scratch c.st.data S q ∨ W q → M q)
    (hp : RtPost rt S c.rt σ' W c.st.data s.data)
    (hg : NoGift c.rt σ' c.st.data) (hl : σ'.live = c.rt.live) (hh : HoleKept c.st.data s.data)
    (hdf : s.data.df = false) : Adv rt M noByte c s σ' :=
  ⟨⟨hp.2.1, hp.2.2.1, hp.2.2.2.2.2.1⟩, hp.1.2, fun q hq ↦ hp.2.2.2.1 q fun h' ↦ hq (by
    rcases h' with h' | h' | h' | h'
    · exact .inl h'
    · exact .inr (.inr (hst q (.inl h')))
    · exact .inr (.inr (hst q (.inr h')))
    · exact .inr (.inl h')), fun q hq ↦ (hg q hq).imp id .inl, by rw [hl]; exact .none fun _ h ↦ h, hh, hdf,
    hp.2.2.2.2.2.2⟩

/-- A library call's return, its runtime state unknown. -/
theorem Ok.adv_lib {S : Nat} {Q : MachineData → MachineData → Prop} (hst : ∀ q, scratch c.st.data S q ∨ W q → M q)
    (h : LibPost rt S c.rt W Q c.st.data s.data) : ∃ σ', Adv rt M noByte c s σ' := by
  obtain ⟨⟨σ', hp, hg, hl⟩, hh, -, hdf⟩ := h
  exact ⟨σ', Ok.adv_call hst hp hg hl hh hdf⟩

/-- **The runtime's precondition at a cut**: `S` bytes of the thread's stack below RSP. -/
theorem Ok.rtPre (hs : Setting rt Pk H I M0) (h : Ok rt Pk H I M0 σ1 d1 M K c) {S : Nat}
    (h1 : S ≤ (rspOf c.st.data).toNat) (h2 : (rspOf c.st.data).toNat + 8 ≤ 2 ^ 64)
    (hst : ∀ q, scratchRet c.st.data S q → M q) :
    RtPre rt S c.rt c.st.data := by
  refine ⟨⟨h1, h2, fun i hi ↦ (h.mem _ (.inl (hst _ ?_))).1⟩, h.rt.1, h.rt.2.1,
    fun p hp ↦ (h.mem p (.inl (hst p hp))).2, h.rt.2.2,
    fun l hl i hi hp ↦ hs.got _ (h.sub _ (hst _ hp)) l hl i hi (by simp [InRange])⟩
  unfold scratchRet InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

end

section
variable {X : Type} [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand X} {I : OneThread X → OneThread X → Prop}
  {J : X → DataMem → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {K K' : X → DataMem → Prop} {c : OneThread X}
   {tb : BitVec 64} {Post : OneThread X → Prop}

omit [Host] in
theorem allIn_post {Rd Wr : BitVec 64 → Prop} {p q : MachineState → Prop} (h : ∀ s, p s → q s) {e : Effects}
    (he : AllIn Rd Wr p e) : AllIn Rd Wr q e := by
  induction e with
  | done a => exact h _ he
  | undefined _ ih => exact fun v ↦ ih v (he v)
  | require_read_access _ _ ih => exact ⟨he.1, ih () he.2⟩
  | require_write_access _ _ ih => exact ⟨he.1, ih () he.2⟩
  | require_exec_access _ _ ih => exact ih () he
  | _ => exact he.elim

/-- The end of a segment, with a weaker claim after it. -/
theorem segEnd_mono {Rd Wr oR oW Sh : BitVec 64 → Prop} {st : MachineState}
    {G G' : (BitVec 64 → Prop) → MachineState → Prop} (h : ∀ fr s, G fr s → G' fr s)
    (he : ThreadSegEnd Host.exe rt Rd Wr oR oW Sh st G) : ThreadSegEnd Host.exe rt Rd Wr oR oW Sh st G' := by
  rcases he with he | ⟨a, h1, h2, h3, h4⟩ | ⟨Y, h1, h2, S, σ, f, Rc, Wc, Q, h3, h4, h5, h6, h7, h8⟩ |
    ⟨S, σ, n, h1, h2, h3, h4, h5, h6⟩
  · exact .inl (h _ _ he)
  · exact .inr (.inl ⟨a, h1, h2, h3, h4.imp (fun ⟨h5, h6⟩ ↦ ⟨h5, step1_mono h6 (h _)⟩) fun h5 ↦ allIn_post (h _) h5⟩)
  · exact .inr (.inr (.inl ⟨Y, h1, h2, S, σ, f, Rc, Wc, Q, h3, h4, h5, h6, h7, fun s hs ↦ h _ _ (h8 s hs)⟩))
  · exact .inr (.inr (.inr ⟨S, σ, n, h1, h2, h3, h4, h5, fun s hs ↦ h _ _ (h6 s hs)⟩))

/-- A segment, with a weaker claim after it. -/
theorem threadSeg_mono {F : Reach} {p q : OneThread X → Prop} (h : ∀ c, p c → q c)
    (hs : ThreadSeg rt Pk tb H I F c p) : ThreadSeg rt Pk tb H I F c q :=
  ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.monoR fun _ ↦ Or.imp id (segEnd_mono fun _ _ ⟨σ', ks, h1, h2⟩ ↦
    ⟨σ', ks, h1, fun c' hi ↦ h _ (h2 c' hi)⟩)⟩

/-- **A run, `J` forgotten**: with the first wait as its end it is `ThreadRun`. -/
theorem Runs.run (h : Runs rt Pk tb H I J Post c) :
    Eventually (fun c post ↦ ∃ F, ThreadSeg rt Pk tb H I F c post) Post c := by
  induction h with
  | done _ hp => exact .done _ hp
  | step _ mid hs _ ih =>
    obtain ⟨F, hs⟩ := hs
    exact .step _ mid ⟨F, threadSeg_mono (fun _ h ↦ h.2) hs⟩ ih

/-- **A run to a cut, then the rest**: the steps read only the thread's bytes and the read-only ones, and write only the
thread's. At the cut the thread keeps the live keys `ks` that it knows it made. -/
theorem Ok.cutK (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    {Q : MachineState → Prop} {ks : MachineState → Nat → Prop}
    (hr : Eventually (ThreadStep Host.exe rt Pk tb (fun q ↦ M q ∨ H.ro q) M)
      (fun s ↦ AtStop s ∨ ((∃ σ', Adv rt M noByte c s σ' ∧ ∀ n, ks s n →
        Pk.Live σ' s.data.dmem n ∧ (c.keys n ∨ ¬ Pk.Live c.rt c.st.data.dmem n)) ∧ Q s)) c.st)
    (cont : ∀ s c', Q s → Ok rt Pk H I M0 σ1 d1 M K c' → After M s c' → c'.keys = ks s →
      Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  refine .step _ (fun c' ↦ Runs rt Pk tb H I J Post c') ⟨⟨fun q ↦ M q ∨ H.ro q, M⟩, fun q hq ↦ ?_,
    fun q hq ↦ ⟨?_, ?_⟩, fun q hq ↦ (h.mine q).mpr hq, hr.monoR fun s hs' ↦ ?_⟩ fun _ h ↦ h
  · exact h.mem q (hq.elim (fun h ↦ h.imp id .inl) .inl)
  · exact hq.imp (h.mine q).mpr id
  · rcases hq with hq | hq
    · exact fun hi ↦ hs.got q (h.sub q hq) "__tls_get_addr" (by simp [runtimeSyms]) _ hi (by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        simp [InRange])
    · exact hs.slot q hq
  · refine hs'.imp id fun ⟨⟨σ', ha, hky⟩, hQ⟩ ↦ .inl ⟨σ', ks s, ⟨ha.rt, ha.own, ha.live, ha.hole,
      fun _ h ↦ h.elim, h.changed ha fun q hq ↦ .inl hq, ?_, hky, fun n _ hw ↦ ?_⟩,
      fun c' hi ↦ ?_⟩
    all_goals have hsame : ∀ q, H.atom q → s.data.dmem.get? q = c.st.data.dmem.get? q := fun q hq ↦
      h.get_eq ha (.inr (.inr hq)) fun hm ↦ (hs.ro q (h.sub q hm)).2 hq
    · exact hs.guar _ _ hsame
    · exact hw.of_agree fun i hi ↦ (hsame _ (hs.dtors i hi)).symm
    have hk : K c.aux s.data.dmem := hK.own _ _ _ h.know hsame
    obtain ⟨h1, h2⟩ := (h.adv hs ha (fun q hq ↦ .inl hq) (fun _ h ↦ h.elim)
      (fun q ↦ ⟨fun h ↦ ⟨h, fun h ↦ h⟩, And.left⟩) hk fun n hn ↦ (hky n hn).1).turn hs hK hi
    have h3 := Ok.turn_keys hs ha.rt hi
    exact ⟨hK.seen _ _ h1.know, cont s c' hQ h1 h2 h3⟩

/-- A run to a cut that keeps no key. -/
theorem Ok.cut (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    {Q : MachineState → Prop}
    (hr : Eventually (ThreadStep Host.exe rt Pk tb (fun q ↦ M q ∨ H.ro q) M)
      (fun s ↦ AtStop s ∨ ((∃ σ', Adv rt M noByte c s σ') ∧ Q s)) c.st)
    (cont : ∀ s c', Q s → Ok rt Pk H I M0 σ1 d1 M K c' → After M s c' → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c :=
  h.cutK hs hK (Q := Q) (ks := fun _ _ ↦ False)
    (hr.monoR fun _ hs' ↦ hs'.imp id fun ⟨⟨σ', ha⟩, hQ⟩ ↦ ⟨⟨σ', ha, fun _ hn ↦ hn.elim⟩, hQ⟩)
    fun s c' hQ hc' ha _ ↦ cont s c' hQ hc' ha

/-- **A walk to a cut**: the environment's writable regions are the thread's bytes, the others the thread's or read-only
ones. The thread keeps its keys. -/
theorem Ok.walkK (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    {code : List Directive}
    {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat} {S : SState} {lv : List Leaf}
    (hp : NativeRustcX64.Placed code k)
    (hw : run code jt cuts i S = some lv) {env : Env} (hwf : env.WFRo) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (hpc : c.st.pc = Host.addrOf (k + i)) (hm : Match env S c.st.data) (h0 : env.mem0 = c.st.data.dmem)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      (M (b + BitVec.ofNat 64 i) ∨ H.ro (b + BitVec.ofNat 64 i)) ∧ (r ∉ env.roRegions → M (b + BitVec.ofNat 64 i)))
    (hwr : ∀ lf ∈ lv, writesOk lf.S = true)
    (cont : ∀ lf ∈ lv, ∀ s, lf.Holds env k s → SameOutside c.st.data.dmem s.data.dmem (Written env lf.S) →
      ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → After M s c' → c'.keys = c.keys →
        Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  refine h.cutK hs hK (ks := fun _ ↦ c.keys) (Q := fun s ↦ ∃ lf ∈ lv, lf.Holds env k s ∧
    SameOutside c.st.data.dmem s.data.dmem (Written env lf.S)) ?_ fun s c' ⟨lf, hlf, h1, h2⟩ ↦ cont lf hlf s h1 h2 c'
  have hpc' : c.st = ⟨c.st.data, Host.addrOf (k + i)⟩ := by rw [← hpc]
  rw [hpc']
  refine (Eventually.of_imp (fun s P hs ↦ .inl (.inl (.inl (step1Acc_iff.mp hs))))
    (run_reachesAcc (Rd := fun q ↦ M q ∨ H.ro q) (Wr := M) hp hw hwf hret hm
      (fun r b n hb i hi ↦ (hreg r b n hb i hi).1) fun r b n hb hr i hi ↦ (hreg r b n hb i hi).2 hr)).monoR
    fun s ⟨lf, hlf, hh⟩ ↦ .inr ⟨⟨c.rt, ?_⟩, lf, hlf, hh, ?_⟩
  · have hso := hh.1.sameOutside_ro hwf
    rw [h0] at hso
    have hWM : ∀ q, Written env lf.S q → M q := by
      intro q ⟨w, hw', b, sz, hb, h1, h2⟩
      have h3 := hwr lf hlf
      simp only [writesOk, List.all_eq_true, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at h3
      obtain ⟨h3, n, hn, h4⟩ := h3 w hw'
      obtain ⟨b', hb'⟩ := hh.1.regions _ _ hn
      rw [hb] at hb'
      cases hb'
      have hq := Env.addr_in_ro hwf hb (a := q) (by omega)
      rw [hq]
      refine (hreg _ _ _ hb _ (by omega)).2 fun hr ↦ ?_
      rw [← hh.1.roRegions] at hr
      simp [hr] at h3
    have hk := hh.1.kept_ro hwf
    rw [h0] at hk
    have ha := h.adv_writes (s := s) (fun q hq ↦ .inl (hWM q hq)) (fun q hq ↦ hs.got q (h.sub q (hWM q hq))) hk hso
      ((hh.1.df.trans hm.df.symm).trans h.df)
    exact ⟨{ ha with same := fun q hq ↦ ha.same q fun h' ↦ hq (h'.imp id (.imp id (hWM q))) },
      h.keys_same (fun q hq ↦ .inl (hWM q hq)) hso⟩
  · have hso := hh.1.sameOutside_ro hwf
    rwa [h0] at hso

/-- `Ok.walkK`, the keys forgotten. -/
theorem Ok.walk (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    {code : List Directive}
    {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat} {S : SState} {lv : List Leaf}
    (hp : NativeRustcX64.Placed code k)
    (hw : run code jt cuts i S = some lv) {env : Env} (hwf : env.WFRo) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (hpc : c.st.pc = Host.addrOf (k + i)) (hm : Match env S c.st.data) (h0 : env.mem0 = c.st.data.dmem)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      (M (b + BitVec.ofNat 64 i) ∨ H.ro (b + BitVec.ofNat 64 i)) ∧ (r ∉ env.roRegions → M (b + BitVec.ofNat 64 i)))
    (hwr : ∀ lf ∈ lv, writesOk lf.S = true)
    (cont : ∀ lf ∈ lv, ∀ s, lf.Holds env k s → SameOutside c.st.data.dmem s.data.dmem (Written env lf.S) →
      ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → After M s c' → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c :=
  h.walkK hs hK hp hw hwf hret hpc hm h0 hreg hwr fun lf hlf s hh hso c' hc' ha _ ↦ cont lf hlf s hh hso c' hc' ha

/-- `CallPost`, the runtime's states forgotten. -/
theorem CallPost.lib {S : Nat} {σ : RtState} {W : BitVec 64 → Prop}
    {Post : RtState → RtState → MachineData → MachineData → Prop} {Q : MachineData → MachineData → Prop}
    {m m' : MachineData} (h : CallPost rt S σ W Post m m') (hQ : ∀ σ', Post σ σ' m m' → Q m m') :
    LibPost rt S σ W Q m m' := by
  obtain ⟨⟨σ', h1, h2, h3, h4⟩, h5, h6⟩ := h
  exact ⟨⟨σ', h1, h2, h3⟩, h5, hQ σ' h4, h6⟩

/-- **A pthread call to a cut**, where the thread keeps the keys `ks`. -/
theorem Ok.callK (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c) {S : Nat}
    {W : BitVec 64 → Prop} {Ret : RtState → RtState → MachineData → MachineData → Prop}
    {ks : MachineState → Nat → Prop}
    (hcall : ∀ post : MachineState → Prop, (∀ s, RetOf (CallPost rt S c.rt W Ret) c.st.data s → post s) →
      ThreadStep Host.exe rt Pk tb (fun q ↦ M q ∨ H.ro q) M c.st post)
    (hst : ∀ q, scratch c.st.data S q ∨ W q → M q)
    (hks : ∀ σ' s, Ret c.rt σ' c.st.data s.data → ∀ n, ks s n →
      Pk.Live σ' s.data.dmem n ∧ (c.keys n ∨ ¬ Pk.Live c.rt c.st.data.dmem n))
    (cont : ∀ s c', RetOf (CallPost rt S c.rt W Ret) c.st.data s → Ok rt Pk H I M0 σ1 d1 M K c' → After M s c' →
      c'.keys = ks s → Runs rt Pk tb H I J Post c') : Runs rt Pk tb H I J Post c :=
  h.cutK hs hK (Q := RetOf (CallPost rt S c.rt W Ret) c.st.data) (ks := ks)
    (.step _ _ (hcall _ fun _ hs' ↦ hs') fun s hs' ↦ by
      obtain ⟨⟨σ', h1, h2, h3, h4⟩, h5, h6⟩ := hs'.2.2
      exact .done _ (.inr ⟨⟨σ', Ok.adv_call hst h1 h2 h3 h5 h6, hks σ' s h4⟩, hs'⟩)) cont

/-- **A library call to a cut**: one step of its contract. -/
theorem Ok.lib (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c) {S : Nat}
    {W : BitVec 64 → Prop} {Q : MachineData → MachineData → Prop}
    (hcall : ∀ post : MachineState → Prop, (∀ s, RetOf (LibPost rt S c.rt W Q) c.st.data s → post s) →
      ThreadStep Host.exe rt Pk tb (fun q ↦ M q ∨ H.ro q) M c.st post)
    (hst : ∀ q, scratch c.st.data S q ∨ W q → M q)
    (cont : ∀ s c', RetOf (LibPost rt S c.rt W Q) c.st.data s → Ok rt Pk H I M0 σ1 d1 M K c' → After M s c' →
      Runs rt Pk tb H I J Post c') : Runs rt Pk tb H I J Post c :=
  h.cut hs hK (Q := RetOf (LibPost rt S c.rt W Q) c.st.data)
    (.step _ _ (hcall _ fun _ hs' ↦ hs') fun _ hs' ↦ .done _ (.inr ⟨Ok.adv_lib hst hs'.2.2, hs'⟩)) cont

/-- What a library call leaves of the thread's bytes. -/
theorem lib_get (h : Ok rt Pk H I M0 σ1 d1 M K c) {S : Nat} {W : BitVec 64 → Prop}
    {Q : MachineData → MachineData → Prop}
    {s : MachineState} (hr : RetOf (LibPost rt S c.rt W Q) c.st.data s) {q : BitVec 64}
    (hq : M q ∨ H.ro q ∨ H.atom q) (h1 : ¬ scratch c.st.data S q) (h2 : ¬ W q) :
    s.data.dmem.get? q = c.st.data.dmem.get? q := by
  obtain ⟨-, -, ⟨σ', hp, -⟩, -⟩ := hr
  exact hp.2.2.2.1 q fun h' ↦ by
    rcases h' with h' | h' | h' | h'
    · exact (h.mem q hq).2 h'
    · exact h1 h'
    · exact h2 h'
    · exact not_isNone_of_isSome (h.mem q hq).1 h'

/-- **An atomic access of a shared word**, then the rest: one instruction, which changes that word only. The thread
keeps its keys, but one that the access stored in `DTORS`. -/
theorem Ok.atomicT (hs : Setting rt Pk H I M0) (hK' : Stable H J K') (h : Ok rt Pk H I M0 σ1 d1 M K c)
    {a : BitVec 64 × Nat} (hal : AlignedWords [a]) (hat : AtomicAt Host.exe [a] c.st)
    (haA : ∀ q, InRange a.1 a.2 q → H.atom q)
    (hg : ∀ q, InRange a.1 a.2 q → GotApart q 1) {Q : MachineState → Prop}
    (hstep : step1 Host.exe c.st fun s ↦ Q s ∧ SameOutside c.st.data.dmem s.data.dmem (InRange a.1 a.2) ∧
      Kept c.st.data.dmem s.data.dmem ∧ s.data.df = false ∧ K' c.aux s.data.dmem ∧
      H.guar c.st.data.dmem s.data.dmem)
    (cont : ∀ s c', Q s → Ok rt Pk H I M0 σ1 d1 M K' c' → After M s c' → (∀ n, c.keys n →
      (WordAt s.data.dmem (addrOf dtorsKeyLabel) 8 n → WordAt c.st.data.dmem (addrOf dtorsKeyLabel) 8 n) → c'.keys n) →
      Runs rt Pk tb H I J Post c') :
    Turn rt Pk tb H I J Post c := by
  refine ⟨⟨noByte, noByte⟩, fun q hq ↦ hq.elim (·.elim) (·.elim),
    fun q hq ↦ hq.elim, fun q hq ↦ hq.elim, .done _ (.inr (.inr (.inl ⟨a, hal, fun q hq ↦ ⟨.inr (haA q hq), fun h' ↦
      h'.2.2 (haA q hq)⟩, hat, .inl ⟨fun q hq h' ↦ h'.2 (haA q hq), ?_⟩⟩)))⟩
  refine step1_mono hstep fun s ⟨hQ, hso, hk, hdf, hk', hgu⟩ ↦ ?_
  have ha := h.adv_writes (s := s) (fun q hq ↦ .inr (haA q hq)) hg hk hso hdf
  have hky := h.keys_same (s := s) (fun q hq ↦ .inr (haA q hq)) hso
  refine ⟨c.rt, fun n ↦ c.keys n ∧ (WordAt s.data.dmem (addrOf dtorsKeyLabel) 8 n →
    WordAt c.st.data.dmem (addrOf dtorsKeyLabel) 8 n), ⟨ha.rt, ha.own, ha.live, ha.hole, fun _ h ↦ h.elim,
    h.changed ha fun q hq ↦ .inr (haA q hq), hgu, fun n hn ↦ hky n hn.1, fun n hn ↦ hn.2⟩, fun c' hi ↦ ?_⟩
  obtain ⟨h1, h2⟩ := (h.adv hs ha (fun q hq ↦ .inr (haA q hq)) (fun _ h ↦ h.elim)
    (fun q ↦ ⟨fun h ↦ ⟨h, fun h ↦ h⟩, And.left⟩) hk' fun n hn ↦ (hky n hn.1).1).turn hs hK' hi
  have h3 := Ok.turn_keys hs ha.rt hi
  exact ⟨hK'.seen _ _ h1.know, cont s c' hQ h1 h2 fun n h4 h5 ↦ by rw [h3]; exact ⟨h4, h5⟩⟩

/-- `Ok.atomicT`, as a run. -/
theorem Ok.atomicK (hs : Setting rt Pk H I M0) (hK' : Stable H J K') (h : Ok rt Pk H I M0 σ1 d1 M K c)
    {a : BitVec 64 × Nat} (hal : AlignedWords [a]) (hat : AtomicAt Host.exe [a] c.st)
    (haA : ∀ q, InRange a.1 a.2 q → H.atom q)
    (hg : ∀ q, InRange a.1 a.2 q → GotApart q 1) {Q : MachineState → Prop}
    (hstep : step1 Host.exe c.st fun s ↦ Q s ∧ SameOutside c.st.data.dmem s.data.dmem (InRange a.1 a.2) ∧
      Kept c.st.data.dmem s.data.dmem ∧ s.data.df = false ∧ K' c.aux s.data.dmem ∧
      H.guar c.st.data.dmem s.data.dmem)
    (cont : ∀ s c', Q s → Ok rt Pk H I M0 σ1 d1 M K' c' → After M s c' → (∀ n, c.keys n →
      (WordAt s.data.dmem (addrOf dtorsKeyLabel) 8 n → WordAt c.st.data.dmem (addrOf dtorsKeyLabel) 8 n) → c'.keys n) →
      Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c :=
  .step _ _ (h.atomicT hs hK' hal hat haA hg hstep cont) fun _ h ↦ h

/-- `Ok.atomicK`, the keys forgotten. -/
theorem Ok.atomic (hs : Setting rt Pk H I M0) (hK' : Stable H J K') (h : Ok rt Pk H I M0 σ1 d1 M K c)
    {a : BitVec 64 × Nat} (hal : AlignedWords [a]) (hat : AtomicAt Host.exe [a] c.st)
    (haA : ∀ q, InRange a.1 a.2 q → H.atom q) (hg : ∀ q, InRange a.1 a.2 q → GotApart q 1) {Q : MachineState → Prop}
    (hstep : step1 Host.exe c.st fun s ↦ Q s ∧ SameOutside c.st.data.dmem s.data.dmem (InRange a.1 a.2) ∧
      Kept c.st.data.dmem s.data.dmem ∧ s.data.df = false ∧ K' c.aux s.data.dmem ∧
      H.guar c.st.data.dmem s.data.dmem)
    (cont : ∀ s c', Q s → Ok rt Pk H I M0 σ1 d1 M K' c' → After M s c' → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c :=
  h.atomicK hs hK' hal hat haA hg hstep fun s c' hQ hc' ha _ ↦ cont s c' hQ hc' ha

end

end

end ProverAsm.Runtime.Worker
