module

public import ProverAsm.Runtime.X64.AllocFrame
public import ProverAsm.Runtime.X64.FinishGrow
import ProverAsm.Runtime.BarFix
import ProverAsm.Runtime.X64.Reserve
import ProverAsm.Heavy

/-!
# The frame of a function that calls the runtime

For the walk by cuts (`At2`) of a function that allocates nothing, entered at `m` with `S` bytes of stack and the runtime at `σ0`, whose calls all
leave from the base of its frame of `F` bytes:

- `RtOut`: the outer memory, the runtime's and the stack below the frame. `frameL`: the regions of its cuts, the frame and the blocks `bs`;
  `OwnBlk`: such a block. `RtRs` (`RtRs.of`): what the cuts ask of the regions.
- `RtNow`: the runtime at a later state. It passes the function's writes (`RtNow.leaf`) and a call (`RtNow.post`), and gives a callee's
  precondition (`RtNow.pre`).
- `OwnBlk.move`, `frame_blk`: a block and a part of the frame, for a callee. `keep_blk`: a block's bytes, which the function did not write.
- `rt_call`: a call leaf and the cut after it. `rt_exit`: a `ret` leaf. `At2.recut`: a cut with other known values.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.X64.FinishGrow (NoH unm_of_kept)

set_option Elab.async false

@[expose] public section

/-- The outer memory: the runtime's, and the stack below the frame. -/
def RtOut (σ0 : RtState) (S F : Nat) (m : MachineData) (q : BitVec 64) : Prop := σ0.own q ∨ LowStack S F m q

/-- The regions of the cuts: the frame with the return address, then the blocks `bs`. -/
def frameL (F : Nat) (m : MachineData) (bs : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  (rspOf m - BitVec.ofNat 64 F, F + 8) :: bs

/-- **A block of the caller or the image**: data memory, neither the runtime's nor on the call's stack. -/
structure OwnBlk (S : Nat) (σ0 : RtState) (m : MachineData) (b : BitVec 64 × Nat) : Prop where
  pos : 0 < b.2
  noWrap : NoWrap b.1 b.2
  byte : ∀ i < b.2, (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isSome ∧ ¬ σ0.own (b.1 + BitVec.ofNat 64 i) ∧
    ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)

/-- **The regions `rs` are the function's**; it writes those not in `ro`, which are no byte of the runtime's GOT slots. -/
structure RtRs [Kraken.Labels] (S F : Nat) (σ0 : RtState) (m : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat) : Prop where
  noWrap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), rs[r]? = some (b, n) → NoWrap b n
  byte : ∀ (r : Nat) (b : BitVec 64) (n : Nat), rs[r]? = some (b, n) → ∀ i < n, (m.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
    ¬ RtOut σ0 S F m (b + BitVec.ofNat 64 i)
  got : ∀ (r : Nat) (b : BitVec 64) (n : Nat), rs[r]? = some (b, n) → r ∉ ro → GotApart b n
  apart : ∀ (r r' : Nat) (b b' : BitVec 64) (n n' : Nat), r ≠ r' → rs[r]? = some (b, n) → rs[r']? = some (b', n') → Apart b n b' n'

/-- **The runtime at a later state `d`** of a function entered at `m`: at `σ`, with the live blocks and the threads as at the entry. -/
structure RtNow [Kraken.Labels] (rt : Runtime) (σ0 σ : RtState) (m d : MachineData) : Prop where
  df : d.df = false
  inv : rt.Inv σ d.dmem
  live : LiveApart σ d.dmem
  tail : RtTail σ0 σ m.dmem d.dmem
  own : ∀ q, σ.own q → σ0.own q ∨ (m.dmem.get? q).isNone
  same : σ.live = σ0.live
  hole : HoleKept m d

/-- The return of a call that takes nothing and hands out nothing: it writes `G` besides its stack and the runtime's memory. -/
structure RtBack [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (G : BitVec 64 → Prop) (m m' : MachineData) : Prop where
  post : RtPost rt S σ σ' G m m'
  gift : NoGift σ σ' m
  same : σ'.live = σ.live
  hole : HoleKept m m'
  df : m'.df = false

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S F Sr : Nat} {σ0 σ σ' : RtState} {m d d1 d2 : MachineData} {rs bs : List (BitVec 64 × Nat)}
  {ro : List Nat} {G : BitVec 64 → Prop}

omit [Kraken.Labels] in
theorem lowStack_ret (hst : StackOk m S) (hF : F ≤ S) {q : BitVec 64} (h : LowStack S F m q) : scratchRet m S q := by
  have := (lowStack_nat hst hF).mp h
  exact (scratchRet_nat hst).mpr (by omega)

/-- **The frame and the blocks `bs`**, those not in `ro` off the runtime's GOT slots, pairwise apart, are the function's regions. -/
theorem RtRs.of (h : RtPre rt S σ0 m) (hF : F ≤ S) (hb : ∀ b ∈ bs, OwnBlk S σ0 m b)
    (hg : ∀ (r : Nat) (b : BitVec 64 × Nat), bs[r]? = some b → r + 1 ∉ ro → GotApart b.1 b.2)
    (hp : bs.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) : RtRs S F σ0 m (frameL F m bs) ro := by
  have hst := h.1
  have hF' := frame_nat hst hF
  have h0 := hst.1
  have h1 := hst.2.1
  have hnat : ∀ i < F + 8, (rspOf m - BitVec.ofNat 64 F + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - F + i := fun i hi ↦ by
    rw [toNat_add_ofNat _ _ (by omega), hF']
  have frame : ∀ i < F + 8, scratchRet m S (rspOf m - BitVec.ofNat 64 F + BitVec.ofNat 64 i) ∧
      ¬ LowStack S F m (rspOf m - BitVec.ofNat 64 F + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [scratchRet_nat hst, lowStack_nat hst hF, hnat i hi]
    omega
  have hnw : NoWrap (rspOf m - BitVec.ofNat 64 F) (F + 8) := by unfold NoWrap; omega
  have hfr : ∀ q, InRange (rspOf m - BitVec.ofNat 64 F) (F + 8) q → scratchRet m S q := fun q hq ↦ by
    have := (Sym.inRange_iff hnw).mp hq
    exact (scratchRet_nat hst).mpr (by omega)
  have hfb : ∀ b ∈ bs, Apart (rspOf m - BitVec.ofNat 64 F) (F + 8) b.1 b.2 := fun b hm ↦
    ProverAsm.Runtime.X64.Reserve.apart_of (P := scratchRet m S) (Q := fun q ↦ ¬ scratchRet m S q) (by omega) (hb b hm).pos
      (fun i hi ↦ (frame i hi).1) (fun i hi ↦ ((hb b hm).byte i hi).2.2) fun _ h h' ↦ h' h
  have sym : ∀ {b b' : BitVec 64} {n n' : Nat}, Apart b n b' n' → Apart b' n' b n := fun h ↦ by unfold Apart at h ⊢; omega
  refine ⟨fun r b n hr ↦ ?_, fun r b n hr i hi ↦ ?_, fun r b n hr hro ↦ ?_, fun r r' b b' n n' hne hr hr' ↦ ?_⟩
  · cases r with
    | zero => simp only [frameL, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr; exact hnw
    | succ r => exact (hb _ (List.mem_of_getElem? hr)).noWrap
  · cases r with
    | zero =>
      simp only [frameL, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨stack_mapped hst (frame i hi).1, fun ho ↦ ho.elim (h.2.2.2.1 _ (frame i hi).1) (frame i hi).2⟩
    | succ r =>
      have hx := (hb _ (List.mem_of_getElem? hr)).byte i hi
      exact ⟨hx.1, fun ho ↦ ho.elim hx.2.1 fun hl ↦ hx.2.2 (lowStack_ret hst hF hl)⟩
  · cases r with
    | zero =>
      simp only [frameL, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact fun l hl i hi hq ↦ h.2.2.2.2.2 l hl i hi (hfr _ hq)
    | succ r => exact hg r _ hr hro
  · cases r with
    | zero =>
      simp only [frameL, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      cases r' with
      | zero => exact absurd rfl hne
      | succ r' => exact hfb _ (List.mem_of_getElem? hr')
    | succ r =>
      cases r' with
      | zero =>
        simp only [frameL, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        exact sym (hfb _ (List.mem_of_getElem? hr))
      | succ r' =>
        obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.mp (show bs[r]? = some (b, n) from hr)
        obtain ⟨hl', hx'⟩ := List.getElem?_eq_some_iff.mp (show bs[r']? = some (b', n') from hr')
        rw [List.pairwise_iff_getElem] at hp
        rcases Nat.lt_or_gt_of_ne (show r ≠ r' by omega) with hlt | hlt
        · have := hp r r' hl hl' hlt
          rwa [hx, hx'] at this
        · have := hp r' r hl' hl hlt
          rw [hx, hx'] at this
          exact sym this

theorem RtRs.wf (h : RtRs S F σ0 m rs ro) {env : Env} (he : env.regions = rs) (hd : env.mem0 = m.dmem) : env.WFRo where
  noWrap r b n hr := h.noWrap r b n (he ▸ hr)
  mapped r b n hr i hi := by rw [hd]; exact (h.byte r b n (he ▸ hr) i hi).1
  disjointOf r r' b b' n n' _ hne hr hr' := h.apart r r' b b' n n' hne (he ▸ hr) (he ▸ hr')

/-- A byte in the ranges `L` of the regions. -/
theorem RtRs.lim (h : RtRs S F σ0 m rs ro) {env : Env} (he : env.regions = rs) {sz : List Nat} (hsz : rs.map (·.2) = sz)
    {L : List (Nat × Nat × Nat)} (hL : limOk sz ro L = true) {q : BitVec 64} (hq : InLim env L q) :
    (m.dmem.get? q).isSome ∧ ¬ RtOut σ0 S F m q ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i := by
  obtain ⟨p, hp, b, n, hb, h1, h2⟩ := hq
  have hp' := List.all_eq_true.mp hL p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] at hp'
  rw [he] at hb
  have hs : sz[p.1]? = some n := by rw [← hsz, List.getElem?_map, hb]; rfl
  rw [hs, Option.getD_some] at hp'
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := q) (n := n) (by omega) (by omega)
  refine ⟨(h.byte p.1 b n hb i hi).1, (h.byte p.1 b n hb i hi).2, fun l hl j hj hq ↦ ?_⟩
  have := h.got p.1 b n hb hp'.1 l hl j hj
  rw [← hq] at this
  exact this (inRange_base_add hi)

omit [Kraken.Labels] in
/-- A byte in the ranges `L`, of which those of the frame lie in its first `F` bytes: it is on the call's stack or in a block. -/
theorem inLim_frame (hst : StackOk m S) (hF : F ≤ S) {env : Env} (he : env.regions = frameL F m bs) {L : List (Nat × Nat × Nat)}
    (hL : ∀ p ∈ L, p.1 = 0 → p.2.2 ≤ F) {q : BitVec 64} (hq : InLim env L q) :
    scratch m S q ∨ ∃ p ∈ L, ∃ (r : Nat) (b : BitVec 64 × Nat), p.1 = r + 1 ∧ bs[r]? = some b ∧ b.1.toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < b.1.toNat + p.2.2 := by
  obtain ⟨⟨r, lo, hi⟩, hp, b, n, hb, h1, h2⟩ := hq
  rw [he] at hb
  cases r with
  | zero =>
    simp only [frameL, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have := hL _ hp rfl
    have hF' := frame_nat hst hF
    have h0 := hst.1
    have h3 := hst.2.1
    have hS : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := frame_nat hst (Nat.le_refl S)
    refine .inl ?_
    unfold scratch
    simp only at h1 h2 this
    rw [Sym.inRange_iff (by omega), hS]
    omega
  | succ r => exact .inr ⟨_, hp, r, (b, n), rfl, hb, h1, h2⟩

/-! ## The runtime -/

/-- **The entry.** -/
theorem RtNow.entry (h : RtPre rt S σ0 m) (hdf : m.df = false) : RtNow rt σ0 σ0 m m :=
  ⟨hdf, h.2.1, h.2.2.1, .refl h.2.2.2.2.1, fun _ hq ↦ .inl hq, rfl, fun _ _ hn ↦ hn⟩

/-- **The function's own writes** `W`, data memory at the entry that is neither the runtime's nor one of its GOT slots. -/
theorem RtNow.write (h : RtNow rt σ0 σ m d1) {W : BitVec 64 → Prop} (hs : SameOutside d1.dmem d2.dmem W) (hk : Kept d1.dmem d2.dmem)
    (hdf : d2.df = d1.df) (hW : ∀ q, W q → (m.dmem.get? q).isSome ∧ ¬ σ0.own q)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) : RtNow rt σ0 σ m d2 := by
  have hn : ∀ q, W q → ¬ (m.dmem.get? q).isNone := fun q hq hn ↦ by
    have := (hW q hq).1
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this
  exact ⟨hdf.trans h.df, rt.inv_frame σ _ _ h.inv fun q hq ↦ hs q fun hw ↦ (h.own q hq).elim (hW q hw).2 (hn q hw),
    LiveApart.of_kept h.live hk, h.tail.frame hs hg, h.own, h.same, fun q hq h0 ↦ by
      rw [hs q fun hw ↦ hn q hw h0]
      exact h.hole q hq h0⟩

/-- What a leaf wrote. -/
theorem RtNow.leaf (h : RtNow rt σ0 σ m d1) (hO : RtRs S F σ0 m rs ro) {env : Env} (he : env.regions = rs) (hwf : env.WFRo)
    (hd : env.mem0 = d1.dmem) {S' : SState} (hm : Match env S' d2) (hdf : d2.df = d1.df) {sz : List Nat} (hsz : rs.map (·.2) = sz)
    {L : List (Nat × Nat × Nat)} (hw : writesWithin S' L = true) (hL : limOk sz ro L = true) : RtNow rt σ0 σ m d2 :=
  h.write (W := InLim env L) (hd ▸ hm.sameOutside_within hwf hw) (hd ▸ hm.kept_ro hwf) hdf
    (fun _ hq ↦ ⟨(hO.lim he hsz hL hq).1, fun ho ↦ (hO.lim he hsz hL hq).2.1 (.inl ho)⟩)
    fun l hl i hi hq ↦ (hO.lim he hsz hL hq).2.2 l hl i hi rfl

/-- **A callee's precondition**, entered from the frame's base. -/
theorem RtNow.pre (h : RtNow rt σ0 σ m d) (hpre : RtPre rt S σ0 m) (hS : Sr + F ≤ S) (hd : rspOf d = rspOf m - BitVec.ofNat 64 F)
    (hk : KeptRel (rtRel σ0.own) m.dmem d.dmem) : RtPre rt Sr σ d := by
  have hst := hpre.1
  have hret : ∀ q, scratchRet d Sr q → scratchRet m S q := fun q hq ↦ callee_ret hst hS hd hq
  refine ⟨callee_stackOk hst hS hd fun q hq ↦ hk.getRt (hpre.2.2.2.1 q hq) (stack_mapped hst hq), h.inv, h.live, fun q hq ho ↦ ?_,
    h.tail.1, fun l hl i hi hq ↦ hpre.2.2.2.2.2 l hl i hi (hret _ hq)⟩
  rcases h.own q ho with ho | hn
  · exact hpre.2.2.2.1 q (hret q hq) ho
  · have := stack_mapped hst (hret q hq)
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this

/-- **A block for a callee** entered from the frame's base. -/
theorem OwnBlk.move {b : BitVec 64 × Nat} (hb : OwnBlk S σ0 m b) (h : RtNow rt σ0 σ m d) (hst : StackOk m S) (hS : Sr + F ≤ S)
    (hd : rspOf d = rspOf m - BitVec.ofNat 64 F) (hk : KeptRel (rtRel σ0.own) m.dmem d.dmem) : OwnBlk Sr σ d b :=
  ⟨hb.pos, hb.noWrap, fun i hi ↦ by
    obtain ⟨h1, h2, h3⟩ := hb.byte i hi
    refine ⟨hk.getRt h2 h1, fun ho ↦ (h.own _ ho).elim h2 fun hn ↦ ?_, fun hq ↦ h3 (callee_ret hst hS hd hq)⟩
    rw [Option.isNone_iff_eq_none.mp hn] at h1
    cases h1⟩

/-- **The frame's bytes `[o, o + n)`**, above the callee's return address, as a block for the callee. -/
theorem frame_blk {o n : Nat} (hpre : RtPre rt S σ0 m) (h : RtNow rt σ0 σ m d) (hS : Sr + F ≤ S)
    (hd : rspOf d = rspOf m - BitVec.ofNat 64 F) (hk : KeptRel (rtRel σ0.own) m.dmem d.dmem) (ho : 8 ≤ o) (hn : 0 < n) (hF : o + n ≤ F + 8) :
    OwnBlk Sr σ d (rspOf m - BitVec.ofNat 64 F + BitVec.ofNat 64 o, n) ∧
      ∀ i < n, scratchRet m S (rspOf m - BitVec.ofNat 64 F + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hst := hpre.1
  have hF' := frame_nat (F := F) hst (by omega)
  have h0 := hst.1
  have h1 := hst.2.1
  have hb : (rspOf m - BitVec.ofNat 64 F + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - F + o := by
    rw [toNat_add_ofNat _ _ (by omega), hF']
  have hi' : ∀ i < n, (rspOf m - BitVec.ofNat 64 F + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - F + o + i :=
    fun i hi ↦ by rw [toNat_add_ofNat _ _ (by omega), hb]
  have hr : ∀ i < n, scratchRet m S (rspOf m - BitVec.ofNat 64 F + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [scratchRet_nat hst, hi' i hi]
    omega
  refine ⟨⟨hn, by unfold NoWrap; simp only; omega, fun i hi ↦ ?_⟩, hr⟩
  have hmap := stack_mapped hst (hr i hi)
  have hown := hpre.2.2.2.1 _ (hr i hi)
  refine ⟨hk.getRt hown hmap, fun ho ↦ (h.own _ ho).elim hown fun hn ↦ ?_, fun hq ↦ ?_⟩
  · rw [Option.isNone_iff_eq_none.mp hn] at hmap
    cases hmap
  · have := ((callee_nat hst hS hd).2.2.1 _).mp hq
    rw [hi' i hi] at this
    omega

/-- **A call's return.** -/
theorem RtNow.post (h : RtNow rt σ0 σ m d1) (hk : KeptRel (rtRel σ0.own) m.dmem d1.dmem) (hq : RtBack rt Sr σ σ' G d1 d2) :
    RtNow rt σ0 σ' m d2 :=
  ⟨hq.df, hq.post.2.1, hq.post.2.2.1, h.tail.trans hq.post.tail, fun q ho ↦ (hq.gift q ho).elim (h.own q) fun hn ↦ hk.isNoneRt hn,
    hq.same.trans h.same, h.hole.trans hq.hole⟩

/-- `memcpy` off the runtime's memory and GOT slots, as a call of the runtime, and the bytes `l` that it copied. -/
theorem rtBack_memcpy (hpre : RtPre rt S σ d1) (hq : UpToScratch S MemcpyPost d1 d2) (hdf : d2.df = false)
    (hD : ∀ i < (reg d1 .rdx).toNat, (d1.dmem.get? (reg d1 .rdi + BitVec.ofNat 64 i)).isSome ∧ ¬ σ.own (reg d1 .rdi + BitVec.ofNat 64 i))
    (hnw : NoWrap (reg d1 .rdi) (reg d1 .rdx).toNat) (hg : GotApart (reg d1 .rdi) (reg d1 .rdx).toNat) {l : List UInt8}
    (hl : l.length = (reg d1 .rdx).toNat) (hsrc : BytesAt d1.dmem (reg d1 .rsi) l)
    (hoff : ∀ i < l.length, ¬ scratch d1 S (reg d1 .rdi + BitVec.ofNat 64 i)) :
    RtBack rt S σ σ (InRange (reg d1 .rdi) (reg d1 .rdx).toNat) d1 d2 ∧ BytesAt d2.dmem (reg d1 .rdi) l := by
  obtain ⟨⟨dd, ⟨-, hby, hs, hsv⟩, hs2⟩, hk⟩ := hq
  have hso : SameOutside d1.dmem d2.dmem (fun p ↦ InRange (reg d1 .rdi) (reg d1 .rdx).toNat p ∨ scratch d1 S p) := fun p hp ↦
    (hs2 p fun h ↦ hp (.inr h)).trans (hs p fun h ↦ hp (.inl h))
  have hW : ∀ q, InRange (reg d1 .rdi) (reg d1 .rdx).toNat q ∨ scratch d1 S q → (d1.dmem.get? q).isSome ∧ ¬ σ.own q := fun q h ↦ by
    rcases h with h | h
    · have := (Sym.inRange_iff hnw).mp h
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg d1 .rdi) (a := q) (n := (reg d1 .rdx).toNat) (by omega) (by omega)
      exact hD i hi
    · have h' : scratchRet d1 S q := by unfold scratch InRange at h; unfold scratchRet InRange; omega
      exact ⟨stack_mapped hpre.1 h', hpre.2.2.2.1 q h'⟩
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ (InRange (reg d1 .rdi) (reg d1 .rdx).toNat (gotAddr l + BitVec.ofNat 64 i) ∨
      scratch d1 S (gotAddr l + BitVec.ofNat 64 i)) := fun l hl i hi h ↦ h.elim (hg l hl i hi) fun h ↦
    hpre.2.2.2.2.2 l hl i hi (by unfold scratch InRange at h; unfold scratchRet InRange; omega)
  refine ⟨⟨⟨⟨hsv.1, fun p _ hp ↦ hk p hp⟩, rt.inv_frame σ _ _ hpre.2.1 fun q ho ↦ hso q fun hw ↦ (hW q hw).2 ho, LiveApart.of_kept hpre.2.2.1 hk,
    hso.mono fun q h ↦ h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inl h), fun q ho ↦ .inl ho,
    GotSlots.of_sameOutside hpre.2.2.2.2.1 hso hgot, rfl, rfl⟩, fun q ho ↦ .inl ho, rfl, fun q _ hn ↦ ?_, hdf⟩, fun i hi ↦ ?_⟩
  swap
  · rw [hs2 _ (hoff i hi), hby i (by rw [NativeRustcX64.bytesOf, List.length_map, List.length_range, ← hl]; exact hi)]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [hsrc i hi]
    rfl
  rw [hso q fun hw ↦ by
    have := (hW q hw).1
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this]
  exact hn

end

/-! ## The cuts -/

section
variable [Host] {rt : Runtime} {k S F Sr : Nat} {σ0 σ : RtState} {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}

/-- **A cut with other known values**: registers and words that hold at the state. -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.recut {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m F Out H A P g st rel) (regs : List (Reg64 × Sym)) (words : List Write)
    (hl : ∀ p ∈ A.labels, A.labels.lookup p.1 = some p.2)
    (hr : ∀ p ∈ regs, st.data.regs.get64 p.1 = p.2.eval (A.envAt k g st.data))
    (hw : ∀ w ∈ words, ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (A.envAt k g st.data)) i)) :
    At2 k m F Out H { A with regs := regs, words := words, vregs := [], bounds := [], aliases := [] } P g st rel :=
  ⟨hA.pc, hA.fixed, ⟨hA.wf.noWrap, hA.wf.mapped, hA.wf.disjointOf⟩,
    Cut2.match_of hr hw (fun p hp ↦ hA.m.labels p.1 p.2 (hl p hp))
      (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h),
    hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

/-- The bytes that a leaf wrote as one value. -/
theorem leaf_bytes {env : Env} {S' : SState} {d : MachineData} (hm : Match env S' d) {r n off w : Nat} {b : BitVec 64} {v : Sym}
    (hb : env.regions[r]? = some (b, n)) (ho : off + w ≤ n) (hw : ∀ t < w, findWrite r (off + t) S'.mem = some (v, t)) {t : Nat} (ht : t < w) :
    d.dmem.get? (b + BitVec.ofNat 64 (off + t)) = some (byteOf (v.eval env) t) := by
  rw [hm.mem r b n hb (off + t) (by omega)]
  unfold memByte
  rw [hw t ht]

/-- **A label region's ghost** is the label. -/
theorem label_ghost {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m F Out H A P g st rel) {l : Label} {r j n : Nat} (hl : A.labels.lookup l = some r) (hr : A.rs[r]? = some (j, n)) :
    g j = (Kraken.label! l).toBitVec := by
  rw [← hA.m.labels l r hl]
  refine (Env.base_eq (n := n) ?_).symm
  show (A.regions g)[r]? = _
  rw [Cut.regions_get, hr]
  rfl

/-- **A block that the function did not write** holds the entry's bytes, for a leaf after a cut whose writes are in the frame. -/
theorem keep_blk (hpre : RtPre rt S σ0 m) (hF : F ≤ S) {bs : List (BitVec 64 × Nat)} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k m F (RtOut σ0 S F m) NoH A P g st (rtRel σ0.own))
    (hreg : A.regions g = frameL F m bs) {Sc : SState} (hm : Match (A.envAt k g st.data) Sc st1.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sc lim = true) (hL : ∀ p ∈ A.dirty ++ lim, p.1 = 0 → p.2.2 ≤ F) {q : BitVec 64}
    (hq : (m.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ ¬ scratchRet m S q)
    (hn : ∀ p ∈ A.dirty ++ lim, ∀ (r : Nat) (b : BitVec 64 × Nat), p.1 = r + 1 → bs[r]? = some b → b.1.toNat + p.2.1 ≤ q.toNat →
      ¬ q.toNat < b.1.toNat + p.2.2) : st1.data.dmem.get? q = m.dmem.get? q := by
  have hl : ¬ InLim (A.envAt k g st.data) (A.dirty ++ lim) q := fun h ↦ by
    rcases inLim_frame hpre.1 hF hreg hL h with h | ⟨p, hp, r, b, h1, h2, h3, h4⟩
    · exact hq.2.2 (BarFix.toRet h)
    · exact hn p hp r b h1 h2 h3 h4
  refine (hm.sameOutside_within hA.wf hw q fun h ↦ hl (inLim_append.mpr (.inr h))).trans (hA.frame q fun h ↦ ?_)
  rcases h with h | h | h | h
  · exact hl (inLim_append.mpr (.inl h))
  · exact h.elim
  · exact h.elim hq.2.1 fun h ↦ hq.2.2 (lowStack_ret hpre.1 hF h)
  · have := hq.1
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **A call leaf from the frame's base** and the cut `B` after it, for a callee that takes nothing: it wrote `G`, in the ranges `clim`. -/
theorem rt_call (hO : RtRs S F σ0 m rs ro) (hpre : RtPre rt S σ0 m) {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m F (RtOut σ0 S F m) NoH A P g st (rtRel σ0.own)) (hreg : A.regions g = rs)
    {Sc : SState} (hm : Match (A.envAt k g st.data) Sc st1.data) {i : Nat} {l : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) (hS : Sr + F ≤ S) (hd : rspOf st1.data = rspOf m - BitVec.ofNat 64 F)
    (hnow : RtNow rt σ0 σ m st1.data) {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.label! l) Pc Qc) (hPc : Pc st1.data) (hi : B.i = i) {res : List (Reg64 × Nat)}
    {lim clim : List (Nat × Nat × Nat)} {p : Nat} (hok : callOk2 [] res [] A B p Sc lim clim [] = true) (hfr : B.rs.length ≤ p)
    (hal : B.aliases = []) (hbd : B.bounds = []) (hcov : (A.dirty ++ lim ++ clim).all (covered [] (exOf res []) A B) = true)
    (hq : ∀ st2 : MachineState, Qc st1.data st2.data → ∃ (σ' : RtState) (G : BitVec 64 → Prop), RtBack rt Sr σ σ' G st1.data st2.data ∧
      (∀ q, G q → InLim (A.envAt k g st.data) clim q) ∧
      (RtNow rt σ0 σ' m st2.data → P' (gC [] res [] (A.envAt k g st.data) st2.data) st2.data)) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k m F (RtOut σ0 S F m) NoH B P' g' st2 (rtRel σ0.own)) st1 := by
  have hk1 : KeptRel (rtRel σ0.own) m.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hst := hpre.1
  -- a region's byte is neither the runtime's nor the callee's stack
  have hbyte : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬ (σ.own (b + BitVec.ofNat 64 i) ∨ scratch st1.data Sr (b + BitVec.ofNat 64 i)) :=
    fun r b n hr i hi ↦ by
      obtain ⟨h1, h2⟩ := hO.byte r b n (hreg ▸ hr) i hi
      refine ⟨hk1.getRt (fun ho ↦ h2 (.inl ho)) h1, fun h ↦ h.elim (fun ho ↦ ?_) fun hs ↦ h2 (.inr (callee_low hst hS hd hs))⟩
      rcases hnow.own _ ho with ho | hn
      · exact h2 (.inl ho)
      · rw [Option.isNone_iff_eq_none.mp hn] at h1
        cases h1
  refine (At2.call (B := B) (P' := P') (H' := NoH) hA hm hpc hspec hPc hi (σ := []) (res := res) (resM := []) (p := p) (lim := lim)
    (clim := clim) (cp := []) (Rc := fun a ↦ σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone) hok fun st2 h2 ↦ ?_).mono
    fun _ h ↦ ⟨_, h⟩
  obtain ⟨σ', G, hback, hG, hP⟩ := hq st2 h2
  exact ⟨CallEff.of_rt_in hback.post hk1 hnow.own (fun a h ↦ .inl (.inl h)) (fun a h ↦ .inl (.inr (callee_low hst hS hd h))) hG
      (fun r b n hr i hi ↦ (hbyte r b n hr i hi).1) (fun r b n hr i hi ↦ (hbyte r b n hr i hi).2),
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none hfr, fun q hq ↦ absurd (hal ▸ hq) List.not_mem_nil,
    fun q hq ↦ absurd (hbd ▸ hq) List.not_mem_nil,
    fun a h ↦ .inl (covered_all (ex := exOf res []) (gC_gok _ _ _ _ _) hcov (h.elim id False.elim)), hP (hnow.post hk1 hback)⟩

/-- **A `ret` leaf**: the function's return, having written `G` besides its stack (`hG`). -/
theorem rt_exit (hF : F ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k m F (RtOut σ0 S F m) NoH A P g st (rtRel σ0.own))
    {Sc : SState} (hm : Match (A.envAt k g st.data) Sc st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk F A.toCut Sc (.var 16) lim = true) (hnow : RtNow rt σ0 σ m st'.data) {G : BitVec 64 → Prop}
    (hG : ∀ q, InLim (A.envAt k g st.data) (A.dirty ++ lim) q → ¬ scratch m S q → ¬ G q → st'.data.dmem.get? q = m.dmem.get? q) :
    st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ RtBack rt S σ0 σ G m st'.data := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  refine ⟨h1, h2, ⟨⟨⟨h3.regs, fun q hq hs ↦ ?_⟩, hnow.inv, hnow.live, fun q hq ↦ ?_, fun q ho ↦ (hnow.own q ho).imp_right .inl, hnow.tail⟩,
    hnow.own, hnow.same, hnow.hole, hnow.df⟩⟩
  · exact (hA.kept.trans (hm.kept_ro hA.wf)).getRt (fun ho ↦ hq (.inl ho)) hs
  · by_cases hl : InLim (A.envAt k g st.data) (A.dirty ++ lim) q
    · exact hG q hl (fun h ↦ hq (.inr (.inl h))) fun h ↦ hq (.inr (.inr (.inl h)))
    · refine h4 q fun h ↦ ?_
      rcases h with h | h | h | h
      · exact hl h
      · exact h.elim
      · refine h.elim (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr (.inl ?_))
        unfold LowStack InRange at h
        unfold scratch InRange
        omega
      · exact hq (.inr (.inr (.inr h)))

end

end

#guard_axioms rtBack_memcpy
#guard_axioms rt_call
#guard_axioms rt_exit
#guard_axioms NativeRustcX64.Sym.Cfg.At2.recut

end ProverAsm.Runtime
