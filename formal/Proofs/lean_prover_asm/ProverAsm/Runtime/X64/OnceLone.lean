module

public import ProverAsm.Runtime.X64.AllocLone
public import ProverAsm.Runtime.X64.OnceMoves
public import ProverAsm.Runtime.ClaimOnce
import ProverAsm.Runtime.SharedRt
import ProverAsm.Heavy

/-!
# A claim that meets a `Once` cell, alone (x86-64)

`OnceGo` is the walk of a claim that shares a `Once` cell with the other claims of its dispatch. With one thread the same claim runs alone, so its walk is a
run of the program, on the C library's contracts (`LoneLib`) and the pinned code of `Once::call`. No second proof of the claim is needed.

- The word is `3` or `0` at each step but while the claim's own initializer runs, where it is `1`: no other claim waits.
- `OnceLonePre`: what the caller shows of the claim's bytes `R` and `W` and of the cell at the entry.
- `OnceHere`: a state of the claim, which holds the blocks `bs` and has published the blocks `pub`; `CellOk`: the cell there, by the claim's mode.
- `CellCall.lone`: an end of a segment at the cell. **`OnceGo.lone`**: the walk, to a stop or to its end in such a state.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.Topo ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Isa
open ProverX64V3Clmul.KeccakGkr (stackOk_mapped not_isNone_of_isSome)

@[expose] public section

/-- **What the caller of such a claim shows**: the runtime's precondition; the bytes `R`, `W` and the cell's are data memory that no callee may find, `W` and
the cell are in no GOT slot of the runtime's, and the cell is off `R`, `W` and the stack; the slot of `__errno_location`, which `Once::call` loads; and the cell
at the entry: not built, or built with its blocks data memory off the runtime and off the claim's bytes. -/
structure OnceLonePre [Kraken.Labels] (O : OnceCell) (rt : Runtime) (S : Nat) (σ0 : RtState) (R W : BitVec 64 → Prop) (m0 : MachineData) : Prop where
  rt : RtPre rt S σ0 m0
  use : ∀ p, R p ∨ W p ∨ O.A p → (m0.dmem.get? p).isSome ∧ ¬ σ0.own p
  got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ (W (gotAddr l + BitVec.ofNat 64 i) ∨ O.A (gotAddr l + BitVec.ofNat 64 i))
  off : ∀ q, R q ∨ W q ∨ scratchRet m0 S q → ¬ O.A q
  word : ∀ q, InRange O.a 4 q → ¬ O.V q
  noWrap : NoWrap O.a 4
  read : ∀ d d', (∀ q, O.V q ∨ InWords (O.H d) q → d'.get? q = d.get? q) → O.H d' = O.H d ∧ (O.I d → O.I d')
  hole : HoleUnmapped m0.dmem
  errno : NoWrap (gotAddr "__errno_location") 8 ∧ ∀ q, InRange (gotAddr "__errno_location") 8 q →
    (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ InRange O.a 4 q
  entry : WordAt m0.dmem O.a 4 3 ∨ O.Built (O.H m0.dmem) m0.dmem ∧ ∀ b ∈ O.H m0.dmem, GotApart b.1 b.2 ∧
    ∀ q, InRange b.1 b.2 q → ((m0.dmem.get? q).isSome ∧ ¬ σ0.own q) ∧ ¬ R q ∧ ¬ W q ∧ ¬ scratchRet m0 S q
  other : ∀ q, O.Z q → (m0.dmem.get? q).isSome ∧ ¬ σ0.own q
  valueOff : O.Built (O.H m0.dmem) m0.dmem → ∀ q, InWords (O.H m0.dmem) q → ¬ O.Z q

/-- What the claim writes outside its blocks: its bytes, the cell's and its stack. -/
abbrev OnceWr (O : OnceCell) (S : Nat) (W : BitVec 64 → Prop) (m0 : MachineData) (q : BitVec 64) : Prop := (W q ∨ O.A q) ∨ scratchRet m0 S q

/-- **A state `m` of the claim** entered at `m0`, which holds the blocks `bs` and has published `pub`. -/
structure OnceHere [Kraken.Labels] (O : OnceCell) (rt : Runtime) (S : Nat) (σ0 : RtState) (W : BitVec 64 → Prop) (m0 : MachineData)
    (σ : RtState) (bs pub : List Blk) (m : MachineData) : Prop where
  body : Body rt σ0 [] (OnceWr O S W m0) σ0.live m0 σ bs m
  live : σ.live.Perm (bs ++ (pub ++ σ0.live))

/-- **The value is there**, with the blocks `hs`: each is published or was there at the entry, off the claim's bytes; it was built at the entry, or the claim
built it. -/
structure CellSeen [Kraken.Labels] (O : OnceCell) (S : Nat) (σ0 : RtState) (R W : BitVec 64 → Prop) (m0 : MachineData) (hs pub : List Blk)
    (m : MachineData) : Prop where
  built : O.Built hs m.dmem
  blocks : ∀ b ∈ hs, (b ∈ pub ∨ GotApart b.1 b.2 ∧ ∀ q, InRange b.1 b.2 q → (m0.dmem.get? q).isSome ∧ ¬ Zone σ0 [] m0 q) ∧
    ∀ q, InRange b.1 b.2 q → ¬ R q ∧ ¬ W q ∧ ¬ scratchRet m0 S q
  origin : (pub = [] ∧ O.Built hs m0.dmem) ∨ WordAt m0.dmem O.a 4 3 ∧ ∀ b, b ∈ pub ↔ b ∈ hs
  other : ∀ q, InWords hs q → ¬ O.Z q

/-- The cell is not built, and as at the entry. -/
structure CellCold [Kraken.Labels] (O : OnceCell) (m0 : MachineData) (pub : List Blk) (m : MachineData) : Prop where
  start : WordAt m0.dmem O.a 4 3
  word : WordAt m.dmem O.a 4 3
  value : ∀ q, O.V q → m.dmem.get? q = m0.dmem.get? q
  pub : pub = []

/-- **The cell in the claim's mode**, `Once::call`'s code placed at `k`. -/
def CellOk [Host] (O : OnceCell) (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (R W : BitVec 64 → Prop) (m0 : MachineData) (pub : List Blk) :
    OnceMode → MachineData → Prop
  | .closed, m => CellCold O m0 pub m ∨ ∃ hs, CellSeen O S σ0 R W m0 hs pub m
  | .seen hs, m => CellSeen O S σ0 R W m0 hs pub m
  | .run o, m => WordAt m0.dmem O.a 4 3 ∧ pub = [] ∧ WordAt m.dmem O.a 4 1 ∧ OnceWalk.Opened k rt o ∧ reg o.m .rdi = O.a ∧
      ∀ q, scratchRet o.m (o.S + onceFrame) q → scratchRet m0 S q

end

public section

/-! ## The entry of a walk's call -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m m' : MachineData}
  {bs : List (BitVec 64 × Nat)} {st : MachineState} {G : List (BitVec 64 × Nat) → MachineState → Prop} {q : BitVec 64}

/-- A call of the walk depends on the claim's entry by its stack only. -/
theorem AllocCall.entry (hr : rspOf m' = rspOf m) (h : AllocCall rt S tb R W m bs st G) : AllocCall rt S tb R W m' bs st G := by
  have e : ∀ q, scratchRet m' S q = scratchRet m S q := fun q ↦ by unfold scratchRet; rw [hr]
  have er : ∀ bs, AllocRd S R W m' bs = AllocRd S R W m bs := fun bs ↦ funext fun q ↦ by unfold AllocRd; rw [e]
  have ew : ∀ bs, AllocWr S W m' bs = AllocWr S W m bs := fun bs ↦ funext fun q ↦ by unfold AllocWr; rw [e]
  have hc : ∀ {S'}, HeapCall rt S S' m st → HeapCall rt S S' m' st := fun h ↦ ⟨h.budget, h.stack, fun q hq ↦ by rw [e]; exact h.sub q hq, h.df⟩
  have cb : ∀ {S' bs X st'}, CallBack S S' R W m' bs X st st' → CallBack S S' R W m bs X st st' := fun {S' bs X st'} h ↦
    ⟨h.pc, h.rsp, h.regs, h.df, by have := h.mem; rwa [er] at this, by have := h.mapped; rwa [er] at this⟩
  have nb : ∀ {bs d p n}, NewBlock S R W m' bs d p n → NewBlock S R W m bs d p n := fun {bs d p n} h ↦
    ⟨h.ne, h.pos, h.mapped, h.noWrap, h.top, by have := h.off; rwa [er] at this, h.size, h.hole, h.got⟩
  cases h with
  | pause h => exact .pause fun d' hd ↦ h d' (by rw [← er]; exact hd)
  | tls h pc idx nw k => exact .tls (hc h) pc idx nw fun st' h1 h2 ↦ k st' (cb h1) h2
  | cxa h pc dso k => exact .cxa (hc h) pc dso fun st' h1 ↦ k st' (cb h1)
  | malloc h pc pos k => exact .malloc (hc h) pc pos fun st' bs' h1 h2 ↦ k st' bs' (cb h1) (h2.imp_right (.imp_left nb))
  | calloc h pc pos k => exact .calloc (hc h) pc pos fun st' bs' h1 ↦ k st' bs' ⟨cb h1.1, h1.2.imp_right (.imp_left nb)⟩
  | memalign h pc al pos nw out k =>
    exact .memalign (hc h) pc al pos nw (fun q hq ↦ by rw [ew]; exact out q hq) fun st' bs' h1 h2 ↦
      k st' bs' (cb h1) (h2.imp_right (.imp_right fun ⟨p, a, b, c⟩ ↦ ⟨p, a, nb b, c⟩))
  | free h pc mem arg k => exact .free (hc h) pc mem arg fun st' h1 ↦ k st' (cb h1)
  | realloc h pc mem arg pos k =>
    exact .realloc (hc h) pc mem arg pos fun st' bs' h1 ↦ k st' bs' (h1.imp (.imp_right (.imp_left cb)) fun ⟨a, b, c⟩ ↦ ⟨cb a, nb b, c⟩)

end

/-! ## The claim's bytes -/

section
variable [Host] {O : OnceCell} {k S : Nat} {rt : Runtime} {σ0 σ σ' : RtState} {R W : BitVec 64 → Prop} {m0 m m' : MachineData}
  {bs bs' pub : List Blk} {md : OnceMode} {p q : BitVec 64}

/-- Two bodies, one after the other: the second one's entry is the first one's state. -/
theorem body_trans {rt : Runtime} {σ1 σ2 : RtState} {W1 W2 : BitVec 64 → Prop} {K L L' P K' : List Blk} {m1 : MachineData}
    (h : Body rt σ0 [] W1 K m0 σ1 L m) (h' : Body rt σ1 L W2 K' m1 σ2 L' m') (hm : m1.dmem = m.dmem) (hW : ∀ p, W2 p → W1 p)
    (hl : σ2.live.Perm (L' ++ (P ++ K))) : Body rt σ0 [] W1 K m0 σ2 L' m' := by
  have up : ∀ {p}, Zone σ1 L m1 p → Zone σ0 [] m0 p := fun hz ↦ h.up (tk := L) (fun _ h ↦ h) (by unfold Zone at *; rwa [hm] at hz)
  exact
    { kept := fun p hz hp ↦ h'.kept p (fun hx ↦ hz (up hx)) (by rw [hm]; exact h.kept p hz hp)
      at_ := h'.at_
      same := fun p hp ↦ (h'.same p fun hx ↦ hp (hx.imp up (hW p))).trans (by rw [hm]; exact h.same p hp)
      own := fun p hp ↦ up (h'.own p hp)
      live := ⟨P, hl⟩
      zone := fun p hp ↦ up (h'.zone p hp)
      hole := h.hole.trans fun p hp hn ↦ h'.hole p hp (by rw [hm]; exact hn)
      thr := ⟨h'.thr.1.trans h.thr.1, h'.thr.2.trans h.thr.2⟩
      new := fun b hb ↦ (h'.new b hb).elim (h.new b) fun hn ↦ .inr fun p hp ↦ up (hn p hp) }

/-- The claim's bytes, the cell's and the stack: data memory at the entry that no callee finds. -/
theorem OnceLonePre.out (h0 : OnceLonePre O rt S σ0 R W m0) (hp : R p ∨ W p ∨ O.A p ∨ scratchRet m0 S p) :
    (m0.dmem.get? p).isSome ∧ ¬ Zone σ0 [] m0 p := by
  have key : (m0.dmem.get? p).isSome → ¬ σ0.own p → (m0.dmem.get? p).isSome ∧ ¬ Zone σ0 [] m0 p := fun h1 h2 ↦
    ⟨h1, fun hz ↦ hz.elim h2 fun hz ↦ hz.elim (not_isNone_of_isSome h1) fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil⟩
  rcases hp with hp | hp | hp | hp
  · exact key (h0.use p (.inl hp)).1 (h0.use p (.inl hp)).2
  · exact key (h0.use p (.inr (.inl hp))).1 (h0.use p (.inr (.inl hp))).2
  · exact key (h0.use p (.inr (.inr hp))).1 (h0.use p (.inr (.inr hp))).2
  · exact key (stackOk_mapped h0.rt.1 hp) (h0.rt.2.2.2.1 p hp)

/-- The job's bytes `O.Z`, the same. -/
theorem OnceLonePre.outZ (h0 : OnceLonePre O rt S σ0 R W m0) (hp : O.Z p) : (m0.dmem.get? p).isSome ∧ ¬ Zone σ0 [] m0 p :=
  ⟨(h0.other p hp).1, fun hz ↦ hz.elim (h0.other p hp).2 fun hz ↦ hz.elim (not_isNone_of_isSome (h0.other p hp).1) fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil⟩

theorem OnceLonePre.wr (h0 : OnceLonePre O rt S σ0 R W m0) : WrOk σ0 [] m0 (OnceWr O S W m0) :=
  ⟨fun _ hp ↦ h0.out (hp.elim (fun hp ↦ hp.elim (fun hp ↦ .inr (.inl hp)) fun hp ↦ .inr (.inr (.inl hp))) fun hp ↦ .inr (.inr (.inr hp))),
    fun l hl i hi hp ↦ hp.elim (h0.got l hl i hi) (h0.rt.2.2.2.2.2 l hl i hi)⟩

/-- Such a byte later: data memory that no callee finds. -/
theorem OnceHere.out (h : OnceHere O rt S σ0 W m0 σ bs pub m) (hp : (m0.dmem.get? p).isSome ∧ ¬ Zone σ0 [] m0 p) :
    (m.dmem.get? p).isSome ∧ ¬ Zone σ bs m p :=
  ⟨h.body.kept p hp.2 hp.1, fun hz ↦ hp.2 (h.body.up (tk := bs) (fun _ h ↦ h) hz)⟩

/-- A live block that the claim does not hold: data memory, and no callee finds it. -/
theorem OnceHere.other (h : OnceHere O rt S σ0 W m0 σ bs pub m) {b : Blk} (hb : b ∈ pub ++ σ0.live) (hq : InRange b.1 b.2 q) :
    (m.dmem.get? q).isSome ∧ ¬ Zone σ bs m q := by
  have hl : b ∈ σ.live := h.live.mem_iff.mpr (List.mem_append_right _ hb)
  obtain ⟨h1, h2, h3⟩ := h.body.at_.2.1
  obtain ⟨i, hi, e⟩ := range_exists hq
  have hm : (m.dmem.get? q).isSome := e ▸ (h3 b hl).1 i hi
  refine ⟨hm, fun hz ↦ ?_⟩
  rcases hz with hz | hz | ⟨b', hb', hq'⟩
  · exact h1 b hl i hi (e ▸ hz)
  · exact not_isNone_of_isSome hm hz
  · have hp : (bs ++ (pub ++ σ0.live)).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := (h.live.pairwise_iff fun {_ _} h ↦ Or.symm h).mp h2
    exact not_inRange_of_apart (h3 b' (h.live.mem_iff.mpr (List.mem_append_left _ hb'))).2.1 (h3 b hl).2.1
      ((List.pairwise_append.mp hp).2.2 b' hb' b hb) hq' hq

/-- A byte of the value's blocks. -/
theorem OnceHere.seenByte (h : OnceHere O rt S σ0 W m0 σ bs pub m) {hs : List Blk} (hc : CellSeen O S σ0 R W m0 hs pub m) {b : Blk} (hb : b ∈ hs)
    (hq : InRange b.1 b.2 q) : (m.dmem.get? q).isSome ∧ ¬ Zone σ bs m q :=
  (hc.blocks b hb).1.elim (fun hp ↦ h.other (List.mem_append_left _ hp) hq) fun hp ↦ h.out (hp.2 q hq)

/-- What the claim reads or writes is off the cell. -/
theorem OnceHere.offCell (h : OnceHere O rt S σ0 W m0 σ bs pub m) (h0 : OnceLonePre O rt S σ0 R W m0) (hq : AllocRd S R W m0 bs q) : ¬ O.A q := fun ha ↦ by
  rcases hq with hq | hq | hq | ⟨l, hl, -, hin⟩ | hq
  · exact h0.off q (.inl hq) ha
  · exact h0.off q (.inr (.inl hq)) ha
  · exact h0.off q (.inr (.inr hq)) ha
  · obtain ⟨i, hi, rfl⟩ := range_exists hin
    exact h0.got l hl i hi (.inr ha)
  · exact (h0.out (.inr (.inr (.inl ha)))).2 (h.body.zone q hq)

/-- **The claim here, as the entry of its next step.** -/
theorem OnceHere.here (h : OnceHere O rt S σ0 W m0 σ bs pub m) (h0 : OnceLonePre O rt S σ0 R W m0) (hc : CellOk O k rt S σ0 R W m0 pub md m) :
    LonePre rt S σ (O.Rd md R) (O.Wr md W) bs (pub ++ σ0.live) { m0 with dmem := m.dmem } where
  rt := (h.body.congr (m' := { m0 with dmem := m.dmem }) rfl).rtPre h0.rt (fun _ ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil) (j := 0)
    (by show rspOf m0 = rspOf m0 - 0#64; exact (BitVec.sub_zero _).symm) (by omega)
  live := h.live
  off p hp hs := (h0.out (.inr (.inr (.inr hs)))).2 (h.body.zone p hp)
  use p hp := by
    have key : R p ∨ W p ∨ O.A p → (m.dmem.get? p).isSome ∧ ¬ Zone σ bs m p := fun hp ↦
      h.out (h0.out (hp.imp_right (.imp_right .inl)))
    rcases hp with (hp | hp) | hp | ⟨-, hp⟩
    · exact key (.inl hp)
    · cases md with
      | closed => exact hp.elim
      | run o => exact key (.inr (.inr (.inr hp)))
      | seen hs =>
        rcases hp with hp | hp | ⟨b, hb, hp⟩
        · exact key (.inr (.inr (.inl hp)))
        · exact key (.inr (.inr (.inr hp)))
        · exact h.seenByte hc hb hp
    · exact key (.inr (.inl hp))
    · exact key (.inr (.inr (.inr hp)))
  got l hl i hi hp := h0.got l hl i hi (hp.imp_right fun hp ↦ .inr hp.2)
  hole p hp := h.body.hole p hp (h0.hole p hp)

/-- A value stays built, if its bytes and its blocks' are as before. -/
theorem OnceLonePre.keepBuilt (h0 : OnceLonePre O rt S σ0 R W m0) {hs : List Blk} {d d' : DataMem} (h : O.Built hs d)
    (hs' : ∀ q, O.A q ∨ InWords hs q → d'.get? q = d.get? q) : O.Built hs d' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := h0.read d d' fun q hq ↦ hs' q (hq.imp .inr fun hq ↦ h2 ▸ hq)
  exact ⟨h1.of_agree fun i hi ↦ hs' _ (.inl (.inl (inRange_add hi))), h4.trans h2, h5 h3⟩

/-- **A step that writes nothing of the cell but what the mode allows** keeps the state of the claim and of the cell. -/
theorem OnceHere.next (h : OnceHere O rt S σ0 W m0 σ bs pub m) (h0 : OnceLonePre O rt S σ0 R W m0) (hc : CellOk O k rt S σ0 R W m0 pub md m)
    (hl : LoneAt rt S σ (O.Wr md W) bs (pub ++ σ0.live) { m0 with dmem := m.dmem } σ' bs' m') :
    OnceHere O rt S σ0 W m0 σ' bs' pub m' ∧ CellOk O k rt S σ0 R W m0 pub md m' := by
  have hw : ∀ p, LoneWr S (O.Wr md W) { m0 with dmem := m.dmem } p → OnceWr O S W m0 p := fun p hp ↦ hp.imp_left fun hp ↦ hp.imp_right fun hp ↦ .inr hp.2
  refine ⟨⟨body_trans h.body hl.body rfl hw hl.live, hl.live⟩, ?_⟩
  -- a byte of the cell that the mode does not give to the claim
  have cell : ∀ q, O.A q → ¬ (md.open?.isSome ∧ O.V q) → m'.dmem.get? q = m.dmem.get? q := fun q hq hn ↦ by
    refine hl.body.same q fun hx ↦ ?_
    rcases hx with hx | (hx | hx) | hx
    · exact (h.out (h0.out (.inr (.inr (.inl hq))))).2 hx
    · exact h0.off q (.inr (.inl hx)) hq
    · exact hn hx
    · exact h0.off q (.inr (.inr hx)) hq
  have seen : ∀ {hs}, md.open? = none → CellSeen O S σ0 R W m0 hs pub m → CellSeen O S σ0 R W m0 hs pub m' := fun {hs} ho hc ↦
    ⟨h0.keepBuilt hc.built fun q hq ↦ hq.elim (fun hq ↦ cell q hq (by rw [ho]; simp)) fun ⟨b, hb, hq⟩ ↦ by
      have h2 := (hc.blocks b hb).2
      refine hl.body.same q fun hx ↦ ?_
      rcases hx with hx | (hx | hx) | hx
      · exact (h.seenByte hc hb hq).2 hx
      · exact (h2 q hq).2.1 hx
      · rw [ho] at hx; simp at hx
      · exact (h2 q hq).2.2 hx, hc.blocks, hc.origin, hc.other⟩
  cases md with
  | closed =>
    refine Or.imp (fun hc ↦ ?_) (fun ⟨hs, hc⟩ ↦ ⟨hs, seen rfl hc⟩) hc
    exact ⟨hc.start, hc.word.of_agree fun i hi ↦ cell _ (.inl (inRange_add hi)) (by simp [OnceMode.open?]),
      fun q hq ↦ (cell q (.inr hq) (by simp [OnceMode.open?])).trans (hc.value q hq), hc.pub⟩
  | seen hs => exact seen rfl hc
  | run o =>
    obtain ⟨h1, h2, h3, h4⟩ := hc
    exact ⟨h1, h2, h3.of_agree fun i hi ↦ cell _ (.inl (inRange_add hi)) fun hx ↦ h0.word _ (inRange_add hi) hx.2, h4⟩

/-- **What the claim sees of a published value.** -/
theorem OnceHere.seenOk (h : OnceHere O rt S σ0 W m0 σ bs pub m) (h0 : OnceLonePre O rt S σ0 R W m0) {hs : List Blk}
    (hc : CellSeen O S σ0 R W m0 hs pub m) : SeenOk O S R W m0 bs hs m.dmem := by
  have got : ∀ b ∈ hs, GotApart b.1 b.2 := fun b hb ↦ (hc.blocks b hb).1.elim
    (fun hp ↦ h.body.at_.2.2.2.1 b (h.live.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ hp)))) And.left
  refine ⟨fun q ⟨b, hb, hq⟩ hr ↦ ?_, fun q ⟨b, hb, hq⟩ hh ↦ ?_, fun q ⟨b, hb, hq⟩ ↦ (h.seenByte hc hb hq).1, got, fun q hq ↦ (h.out (h0.out (.inr (.inr (.inl hq))))).1, hc.other⟩
  · obtain ⟨h1, h2, h4⟩ := (hc.blocks b hb).2 q hq
    rcases hr with hr | hr | hr | ⟨l, hl, -, hin⟩ | hr
    · exact h1 hr
    · exact h2 hr
    · exact h4 hr
    · obtain ⟨i, hi, rfl⟩ := range_exists hin
      exact got b hb l hl i hi hq
    · exact (h.seenByte hc hb hq).2 (.inr (.inr hr))
  · exact not_isNone_of_isSome (h.seenByte hc hb hq).1 (h.body.hole q hh (h0.hole q hh))

/-- **The claim's own write** of the cell or its stack, no byte unmapped. -/
theorem OnceHere.write (h : OnceHere O rt S σ0 W m0 σ bs pub m) (h0 : OnceLonePre O rt S σ0 R W m0) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem fun q ↦ InRange O.a 4 q ∨ scratchRet m0 S q) : OnceHere O rt S σ0 W m0 σ bs pub m' :=
  ⟨h.body.write h0.wr hk hs fun _ hp ↦ .inl (hp.imp (fun hp ↦ .inr (.inl hp)) id), h.live⟩

end

/-! ## The ends at the cell -/

section
variable [Host] {O : OnceCell} {k S : Nat} {rt : Runtime} {tb : BitVec 64} {σ0 σ : RtState} {R W : BitVec 64 → Prop} {m0 : MachineData}
  {bs pub : List Blk} {md : OnceMode} {st : MachineState} {G End : List Blk → OnceMode → MachineState → Prop} {stop : MachineState → Prop}

/-- **`Once::call`'s precondition** at the claim's call, for the runtime there. -/
theorem OnceHere.oncePre (h : OnceHere O rt S σ0 W m0 σ bs pub st.data) (h0 : OnceLonePre O rt S σ0 R W m0) {S' : Nat} {f : Int64}
    (he : OnceEntry O rt S S' R W m0 bs f st) (hw : WordAt st.data.dmem O.a 4 3 ∨ WordAt st.data.dmem O.a 4 0) : OncePre rt S' σ f st.data := by
  have cell : ∀ q, InRange O.a 4 q → ¬ σ.own q ∧ ¬ scratchRet m0 S q := fun q hq ↦
    ⟨fun ho ↦ (h.out (h0.out (.inr (.inr (.inl (.inl hq)))))).2 (.inl ho), fun hs ↦ h0.off q (.inr (.inr hs)) (.inl hq)⟩
  have hsub := he.sub
  have hrt : RtPre rt (S' + onceFrame) σ st.data :=
    ⟨he.stack, h.body.at_.1, h.body.at_.2.1, fun q hq ho ↦ (h.out (h0.out (.inr (.inr (.inr (hsub q hq)))))).2 (.inl ho), h.body.at_.2.2,
      fun l hl i hi hq ↦ h0.rt.2.2.2.2.2 l hl i hi (hsub _ hq)⟩
  have hcell := he.cell
  refine ⟨hrt, he.df, he.align, by rwa [hcell], by rw [hcell]; exact h0.noWrap, fun p hp ↦ ?_, fun l hl i hi hin ↦ ?_, he.vt, he.vtNoWrap,
    fun p hp ↦ ⟨(he.vtOwn p hp).2, fun hin ↦ h.offCell h0 (he.vtOwn p hp).1 (.inl (hcell ▸ hin))⟩, ⟨fun i hi ↦ ?_, h0.errno.1, fun i hi hs ↦ ?_⟩, ?_⟩
  · rw [hcell] at hp
    exact ⟨(cell p hp).1, fun hs ↦ (cell p hp).2 (hsub p hs)⟩
  · rw [hcell] at hin
    exact h0.got l hl i hi (.inr (.inl hin))
  · obtain ⟨h1, h2, -⟩ := h0.errno.2 _ (inRange_add hi)
    refine h.body.kept _ (fun hz ↦ ?_) h1
    exact hz.elim h2 fun hz ↦ hz.elim (not_isNone_of_isSome h1) fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
  · exact (h0.errno.2 _ (inRange_add hi)).2.2.1 (hsub _ hs)
  · rw [hcell]
    exact OnceWalk.apart_of_no_byte (by decide) (by decide) h0.noWrap fun i hi hin ↦ (h0.errno.2 _ (inRange_add hi)).2.2.2 hin

/-- **The claim at its entry.** -/
theorem OnceLonePre.start (h0 : OnceLonePre O rt S σ0 R W m0) : OnceHere O rt S σ0 W m0 σ0 [] [] m0 ∧ CellOk O k rt S σ0 R W m0 [] .closed m0 := by
  refine ⟨⟨Body.start h0.rt (.refl _), .refl _⟩, h0.entry.imp (fun h ↦ ⟨h, h, fun _ _ ↦ rfl, rfl⟩) fun ⟨h1, h2⟩ ↦ ⟨_, h1, fun b hb ↦ ?_, .inl ⟨rfl, h1⟩, h0.valueOff h1⟩⟩
  obtain ⟨h3, h4⟩ := h2 b hb
  refine ⟨.inr ⟨h3, fun q hq ↦ ⟨(h4 q hq).1.1, fun hz ↦ ?_⟩⟩, fun q hq ↦ (h4 q hq).2⟩
  exact hz.elim (h4 q hq).1.2 fun hz ↦ hz.elim (not_isNone_of_isSome (h4 q hq).1.1) fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil

/-- **An end of a segment at the cell**, as a run of the program. -/
theorem CellCall.lone (hp : NativeRustcX64.Placed OnceCall.code k) (h0 : OnceLonePre O rt S σ0 R W m0) (h : OnceHere O rt S σ0 W m0 σ bs pub st.data)
    (hc : CellOk O k rt S σ0 R W m0 pub md st.data) (hcall : CellCall O rt S R W m0 bs md st G) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ bs' pub' md', OnceHere O rt S σ0 W m0 σ bs' pub' st'.data ∧ CellOk O k rt S σ0 R W m0 pub' md' st'.data ∧
      G bs' md' st') st := by
  cases hcall with
  | load at_ step =>
    have hst := step fun q hq ↦ (h.out (h0.out (.inr (.inr (.inl hq))))).1
    refine .step _ _ (Kraken.Effects.AllAcc.step1 (step1Acc_iff.mpr (step1In_writes hst))) fun s1 h1 ↦ .done _ ?_
    obtain ⟨hd, h2, h3⟩ := h1.1
    have h' : OnceHere O rt S σ0 W m0 σ bs pub s1.data := ⟨h.body.congr hd, h.live⟩
    rcases hc with hc | ⟨hs, hc⟩
    · refine ⟨bs, pub, .closed, h', .inl ⟨hc.start, by rw [hd]; exact hc.word, fun q hq ↦ by rw [hd]; exact hc.value q hq, hc.pub⟩, ?_⟩
      exact h2 3 (.inl rfl) hc.word s1.data.dmem fun q _ ↦ by rw [hd]
    · have hc' : CellSeen O S σ0 R W m0 hs pub s1.data := ⟨by rw [hd]; exact hc.built, hc.blocks, hc.origin, hc.other⟩
      exact ⟨bs, pub, .seen hs, h', hc', h3 hs hc.built s1.data.dmem (fun q _ ↦ by rw [hd]) hc'.built (h'.seenOk h0 hc')⟩
  | @call _ _ S' f he hbegin hdone =>
    have hsc : ∀ q, scratch st.data (S' + onceFrame) q → scratchRet m0 S q := fun q hq ↦ he.sub q (by
      unfold scratch InRange at hq
      unfold scratchRet InRange
      omega)
    obtain ⟨m, pc⟩ := st
    have hpc := he.pc
    dsimp only at hpc h hc hsc
    subst hpc
    have hcell : reg m .rdi = O.a := he.cell
    rcases hc with hc | ⟨hs, hc⟩
    · -- the claim builds the value
      have hpre := h.oncePre h0 he (.inl hc.word)
      have h3 : WordAt m.dmem (reg m .rdi) 4 3 := by rw [hcell]; exact hc.word
      refine (OnceWalk.entry3_reaches hp hpre h3).monoR fun t ht ↦ ?_
      obtain ⟨t, pc'⟩ := t
      obtain ⟨hmt, -, hpc', hra⟩ := ht
      dsimp only at hmt hpc' hra
      obtain rfl : pc' = f := hpc'.trans (Int64.ofBitVec_toBitVec f)
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := (OnceWalk.callback hpre h3 hmt).1
      have hs : SameOutside m.dmem t.dmem fun q ↦ InRange O.a 4 q ∨ scratchRet m0 S q := fun q hq ↦ b6 q fun hx ↦
        hq (hx.symm.imp (fun hx ↦ hcell ▸ hx) fun hx ↦ hsc q (OnceWalk.frame_scratch hpre.1 hx).1)
      have h1 := OnceWalk.word_one hmt
      rw [hcell] at h1
      refine ⟨bs, pub, .run ⟨S', m, t⟩, h.write h0 b5 hs, ⟨hc.start, hc.pub, h1, ⟨σ, _, hpre, h3, hmt, hra⟩, hcell, he.sub⟩, hbegin _ _ ?_⟩
      exact
        { size := rfl
          entry := rfl
          pc := rfl
          regs := rfl
          agree := fun _ _ ↦ rfl
          rsp := b1
          align := b2
          rdi := b3
          df := b4
          mem := fun q hq hn ↦ b6 q fun hx ↦ hx.elim hn fun hx ↦ h.offCell h0 hq (.inl (hcell ▸ hx))
          mapped := fun q hq ↦ b5 q (hq.elim (fun hq ↦ by
              have := h.here h0 (md := .closed) (k := k) (.inl hc)
              refine (LoneAt.rd this.start this (q := q) ?_).1
              exact hq.imp .inl (.imp .inl id)) fun hq ↦ (h.out (h0.out (.inr (.inr (.inl (.inr hq)))))).1)
          stack := b7.1 }
    · -- the value is there
      have hpre := h.oncePre h0 he (.inr hc.built.1)
      have h3 : WordAt m.dmem (reg m .rdi) 4 0 := by rw [hcell]; exact hc.built.1
      refine (OnceWalk.zero_run hp hpre h3 (Q := fun _ _ _ ↦ True)).monoR fun t ht ↦ ?_
      obtain ⟨h1, h2, hsv, hdf, -, hz, -⟩ := ht
      obtain ⟨z1, z2⟩ := hz h3
      have h' : OnceHere O rt S σ0 W m0 σ bs pub t.data := h.write h0 z1 fun q hq ↦ z2 q fun hx ↦ hq (.inr (hsc q hx))
      have hc' : CellSeen O S σ0 R W m0 hs pub t.data := ⟨h0.keepBuilt hc.built fun q hq ↦ z2 q fun hx ↦ by
        rcases hq with hq | ⟨b, hb, hq⟩
        · exact h0.off q (.inr (.inr (hsc q hx))) hq
        · exact ((hc.blocks b hb).2 q hq).2.2 (hsc q hx), hc.blocks, hc.origin, hc.other⟩
      exact ⟨bs, pub, .seen hs, h', hc', hdone hs t ⟨h1, h2, hsv.1, hdf, fun q _ hn _ ↦ z2 q hn, fun q _ hq ↦ z1 q hq⟩ hc'.built (h'.seenOk h0 hc')⟩
  | @publish o st G hs hr hback =>
    obtain ⟨hw0, rfl, hw1, hopen, hrdi, hsub⟩ := hc
    have hsc : ∀ q, scratch o.m (o.S + onceFrame) q → scratchRet m0 S q := fun q hq ↦ hsub q (by
      unfold scratch InRange at hq
      unfold scratchRet InRange
      omega)
    have hw1' : WordAt st.data.dmem (reg o.m .rdi) 4 1 := by rw [hrdi]; exact hw1
    refine OnceWalk.end_lone hp hopen (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) ⟨hr.pc, hr.rsp, hr.regs, hr.df, hr.frame, .inl hw1', fun _ _ ↦ trivial,
      fun _ _ ↦ trivial, fun st' h1 h2 h3 h4 h5 h6 h7 h8 ↦ ?_⟩ (fun q hq ↦ (h.out (h0.out (.inr (.inr (.inr (hsub q hq)))))).1) hw1'
    rw [hrdi] at h7 h8
    have hW := h.write h0 h5 fun q hq ↦ h8 q fun hx ↦ hq (hx.imp_right (hsc q))
    have hperm : bs.Perm (bs.filter (fun b ↦ decide (b ∈ hs)) ++ bs.filter fun b ↦ decide (b ∉ hs)) := by
      refine (List.filter_append_perm (fun b ↦ decide (b ∈ hs)) bs).symm.trans (List.Perm.append_left _ (.of_eq (List.filter_congr fun b _ ↦ ?_)))
      simp
    have own : ∀ {b q}, b ∈ hs → InRange b.1 b.2 q → ¬ R q ∧ ¬ W q ∧ ¬ O.A q ∧ ¬ scratchRet m0 S q := fun hb hq ↦ by
      have hz := h.body.zone _ ⟨_, hr.mine _ hb, hq⟩
      exact ⟨fun hx ↦ (h0.out (.inl hx)).2 hz, fun hx ↦ (h0.out (.inr (.inl hx))).2 hz, fun hx ↦ (h0.out (.inr (.inr (.inl hx)))).2 hz,
        fun hx ↦ (h0.out (.inr (.inr (.inr hx)))).2 hz⟩
    have hbuilt : O.Built hs st'.data.dmem := by
      obtain ⟨e1, e2⟩ := h0.read st.data.dmem st'.data.dmem fun q hq ↦ h8 q fun hx ↦ by
        rcases hq with hq | ⟨b, hb, hq⟩
        · exact hx.elim (fun hx ↦ h0.word q hx hq) fun hx ↦ h0.off q (.inr (.inr (hsc q hx))) (.inr hq)
        · obtain ⟨-, -, o3, o4⟩ := own (hr.blocks ▸ hb) hq
          exact hx.elim (fun hx ↦ o3 (.inl hx)) fun hx ↦ o4 (hsc q hx)
      exact ⟨h7, e1.trans hr.blocks, e2 hr.value⟩
    refine ⟨_, bs.filter (fun b ↦ decide (b ∈ hs)), .seen hs, ⟨hW.body.leak hperm, ?_⟩, ⟨hbuilt, fun b hb ↦ ⟨?_, fun q hq ↦ have o := own hb hq; ⟨o.1, o.2.1, o.2.2.2⟩⟩, .inr ⟨hw0, fun b ↦ ?_⟩,
        fun q ⟨b, hb, hq⟩ hx ↦ (h0.outZ hx).2 (h.body.zone _ ⟨b, hr.mine b hb, hq⟩)⟩,
      hback st' ⟨h1, h2, h3, h4, fun q hq hn ↦ h8 q fun hx ↦ hx.elim (fun hx ↦ ?_) hn, fun q _ hq ↦ h5 q hq, hbuilt⟩⟩
    · refine h.live.trans ((hperm.append_right _).trans ?_)
      rw [List.append_assoc]
      exact List.perm_append_comm_assoc _ _ _
    · exact .inl (List.mem_filter.mpr ⟨hr.mine b hb, by simpa using hb⟩)
    · rw [List.mem_filter]
      exact ⟨fun hx ↦ by simpa using hx.2, fun hx ↦ ⟨hr.mine b hx, by simpa using hx⟩⟩
    · exact hq.elim (fun hq ↦ h.offCell h0 hq (.inl hx)) (h0.word q hx)

/-- **The walk of a claim that meets the cell, alone**: a run of the program to a stop, or to the walk's end `End`, with no call of `Once::call` open. -/
theorem OnceGo.lone {End : List Blk → MachineState → Prop} (L : LoneLib rt tb) (hp : NativeRustcX64.Placed OnceCall.code k) (h0 : OnceLonePre O rt S σ0 R W m0) :
    ∀ (n : Nat) (bs pub : List Blk) (md : OnceMode) (σ : RtState) (st : MachineState), OnceHere O rt S σ0 W m0 σ bs pub st.data →
      CellOk O k rt S σ0 R W m0 pub md st.data → OnceGo O rt S tb R W m0 stop End n bs md st →
      Eventually (step1 Host.exe) (fun st' ↦ stop st' ∨ ∃ σ' bs' pub' md', OnceHere O rt S σ0 W m0 σ' bs' pub' st'.data ∧
        CellOk O k rt S σ0 R W m0 pub' md' st'.data ∧ md'.open? = none ∧ End bs' st') st
  | 0, bs, pub, md, σ, st, h, hc, hg => by
    rw [OnceGo] at hg
    refine (L.quiet (run_data hg (.of_inv (h.here h0 hc).start.body.at_.1 fun q hq ↦ ((h.here h0 hc).start.rd (h.here h0 hc) (hq.elim id (fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inr (.inr (.inr h)))))).2))).monoR fun st1 h1 ↦ h1.imp_right fun ⟨hr, ho, he⟩ ↦ ?_
    obtain ⟨h', hc'⟩ := h.next h0 hc ((h.here h0 hc).start.ran (h.here h0 hc) hr)
    exact ⟨σ, bs, pub, md, h', hc', ho, he⟩
  | n + 1, bs, pub, md, σ, st, h, hc, hg => by
    rw [OnceGo] at hg
    refine (L.quiet (run_data hg (.of_inv (h.here h0 hc).start.body.at_.1 fun q hq ↦ ((h.here h0 hc).start.rd (h.here h0 hc) (hq.elim id (fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inr (.inr (.inr h)))))).2))).bindR fun st1 h1 ↦ ?_
    rcases h1 with h1 | ⟨hr, hcall⟩
    · exact .done _ (.inl h1)
    have H := h.here h0 hc
    have hl := H.start.ran H hr
    cases hcall with
    | alloc ha =>
      refine (AllocCall.lone L H hl (AllocCall.entry (m := m0) (m' := { m0 with dmem := st.data.dmem }) rfl ha)).bindR fun st2 ⟨σ', bs', h2, h3⟩ ↦ ?_
      obtain ⟨h', hc'⟩ := h.next h0 hc h2
      exact OnceGo.lone L hp h0 n bs' pub md σ' st2 h' hc' (h3 fun q hq ha ↦ (ha.elim (fun ha ↦ h0.out (.inr (.inr (.inl ha)))) h0.outZ).2 (h'.body.zone q hq))
    | cell hcell =>
      obtain ⟨h', hc'⟩ := h.next h0 hc hl
      exact (CellCall.lone hp h0 h' hc' hcell).bindR fun st2 ⟨bs', pub', md', h2, h3, h4⟩ ↦ OnceGo.lone L hp h0 n bs' pub' md' σ st2 h2 h3 h4

end

end

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.CellCall.lone
#guard_axioms ProverAsm.Runtime.OnceGo.lone
