module

public import ProverX64V3Clmul.Hints.Init

/-!
# `Once::call`'s call in `OnceLock::initialize`: `TABLE`'s closure at its entry (x86-64)

What the program's own run and a claim's share of the call: `OnceCallback`'s facts of the closure's entry `m1`, but for the
runtime's, give the closure's precondition.

- `OnceSite.geo`: where the stack, the caller's frame, `TABLE` and the constants are;
- `OnceSite.closure_pre`: `TableClosurePre` at `m1`, under any runtime that owns none of the call's bytes (`SiteByte`);
- `OnceSite.closure_frame`: the closure's run leaves `Once::call`'s frame and the word.
-/

namespace ProverX64V3Clmul.Hints.Init

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints

@[expose] public section

/-- **Where things are at `Once::call`'s entry** in `OnceLock::initialize`: RSP `r0`, `TABLE` at `t`, off the stack and the
caller's frame, and the constants off all of them. -/
structure SiteGeo [Kraken.Labels] (S : Nat) (σ : RtState) (m : MachineData) (r0 t : Nat) : Prop where
  sp : (rspOf m).toNat = r0
  tb : (addrOf tableLabel).toNat = t
  tTop : t + 664 ≤ 2 ^ 64
  room : onceStack S ≤ r0
  top : r0 + 56 ≤ 2 ^ 64
  off : t + 664 ≤ r0 - onceStack S ∨ r0 + 56 ≤ t
  zone : ∀ p : BitVec 64, r0 - onceStack S ≤ p.toNat → p.toNat < r0 + 56 → ¬ σ.own p ∧ (m.dmem.get? p).isSome
  const : ∀ p, ConstByte p → (p.toNat < r0 - onceStack S ∨ r0 + 56 ≤ p.toNat) ∧ ¬ InRange (addrOf tableLabel) tableBytes p

/-- **The bytes that the closure's call takes as the caller's**: the constants, `Once::call`'s frame with the caller's 56 bytes above
it, and `TABLE`. -/
def SiteByte [Kraken.Labels] (m : MachineData) (p : BitVec 64) : Prop :=
  ConstByte p ∨ ((rspOf m).toNat - 112 ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 56) ∨ InRange (addrOf tableLabel) tableBytes p

end

public section

/-! The closure's stack, `a` bytes below RSP `r0 - j`. `a` is a variable: with `S + closureFrame` for it, `omega` compares the
stacks by peeling the offsets one by one, past the maximum recursion depth. -/

theorem num_top {r0 j a : Nat} (hT : a + 112 ≤ r0) (hj : j ≤ 112) : r0 - j - a + (a + 8) ≤ r0 + 8 := by omega
theorem num_low {r0 j a : Nat} (hj : j ≤ 112) : r0 - (a + 112) ≤ r0 - j - a := by omega
theorem num_le {r0 j a : Nat} (hT : a + 112 ≤ r0) (hj : j ≤ 112) : a ≤ r0 - j := by omega
theorem num_stk {r0 n : Nat} (hT : n ≤ r0) : r0 - n + (n + 8) ≤ r0 + 8 := by omega

theorem sub_sub_self64 (x y : BitVec 64) : x - (x - y) = y := by
  have h := BitVec.add_sub_cancel y (x - y)
  rwa [BitVec.add_comm, BitVec.sub_add_cancel] at h

theorem const_move [Kraken.Labels] {σ σ1 : RtState} {m : MachineData} {n : Nat} {a : BitVec 64} {k : Nat}
    (h : ConstArea σ m n a k) (ho : ∀ p, InRange a k p → ¬ σ1.own p) : ConstArea σ1 m n a k :=
  ⟨h.1, h.2.1, fun _ hi ↦ ho _ (inRange_off0 hi)⟩

/-- The constants at a state of the runtime that does not own them. -/
theorem consts_move [Kraken.Labels] {σ σ1 : RtState} (ho : ∀ p, ConstByte p → ¬ σ1.own p) {m : MachineData} {n : Nat}
    (h : HintsConsts σ m n) : HintsConsts σ1 m n :=
  ⟨fun l hl ↦ ⟨(h.1 l hl).1, (h.1 l hl).2.1, const_move (h.1 l hl).2.2 fun p hp ↦ ho p (.inl ⟨l, hl, hp⟩)⟩,
    ⟨h.2.1.1, ⟨h.2.1.2.1.1, const_move h.2.1.2.1.2 fun p hp ↦ ho p (.inr (.inr hp))⟩, h.2.1.2.2⟩,
    const_move h.2.2 fun p hp ↦ ho p (.inr (.inl hp))⟩

variable [Host] {C : RunCfg} {V : TableView} {S : Nat} {σ : RtState} {m : MachineData}

theorem _root_.ProverX64V3Clmul.Hints.OnceSite.geo (H : OnceSite C V S σ m) : ∃ r0 t, SiteGeo S σ m r0 t := by
  have hrt : RtPre C.rt (onceStack S) σ m := H.rt
  have hcs := H.consts
  have hct := H.off
  obtain ⟨⟨hTnw, -, -⟩, -⟩ := H.tab
  set A := S + closureFrame with hA
  have hN : onceStack S = A + 112 := rfl
  set N := onceStack S with hNdef
  obtain ⟨hT, -, -⟩ := id hrt.1
  have htop := H.top
  set r0 := (rspOf m).toNat with hr0
  set T := addrOf tableLabel with hTdef
  obtain ⟨t, ht⟩ : ∃ t, T.toNat = t := ⟨_, rfl⟩
  have hTnw' : t + 664 ≤ 2 ^ 64 := by rw [← ht]; exact hTnw
  have hstkN : (rspOf m - BitVec.ofNat 64 N).toNat = r0 - N := KeccakGkr.toNat_sub_of_le hT
  have hTap : t + 664 ≤ r0 - N ∨ r0 + 56 ≤ t := by
    have := H.tabOff
    unfold Apart at this
    rw [hstkN, ← hTdef, ht] at this
    simp only [tableBytes] at this
    omega
  have hsr : ∀ p, scratchRet m N p ↔ r0 - N ≤ p.toNat ∧ p.toNat < r0 + 8 := fun p ↦ scratchRet_iff hT (by omega)
  have hf56 : ∀ p, InRange (rspOf m) 56 p ↔ r0 ≤ p.toNat ∧ p.toNat < r0 + 56 := fun p ↦ inRange_num rfl htop
  -- The stack and the caller's frame: `Z`.
  have hZ : ∀ p : BitVec 64, r0 - N ≤ p.toNat → p.toNat < r0 + 56 → ¬ σ.own p ∧ (m.dmem.get? p).isSome := fun p h1 h2 ↦ by
    by_cases h : p.toNat < r0
    · have hs : scratchRet m N p := (hsr p).2 ⟨h1, by omega⟩
      exact ⟨hrt.2.2.2.1 p hs, stackOk_mapped hrt.1 hs⟩
    · have := H.frame p ((hf56 p).2 ⟨by omega, h2⟩)
      exact ⟨this.1, this.2.1⟩
  have hTr : ∀ p, InRange T tableBytes p ↔ t ≤ p.toNat ∧ p.toNat < t + 664 := fun p ↦ inRange_num ht hTnw'
  -- The constants: off the stack, the caller's frame and `TABLE`.
  have hconst : ∀ p, ConstByte p → (p.toNat < r0 - N ∨ r0 + 56 ≤ p.toNat) ∧ ¬ InRange T tableBytes p := by
    have key : ∀ (a : BitVec 64) (n : Nat), ConstArea σ m N a n → Apart a n T tableBytes →
        ∀ p, InRange a n p → (p.toNat < r0 - N ∨ r0 + 8 ≤ p.toNat) ∧ ¬ InRange T tableBytes p := by
      rintro a n ⟨hnw, hap, -⟩ hapT p hin
      unfold Apart at hap hapT; unfold NoWrap at hnw
      rw [hstkN] at hap; rw [ht] at hapT
      rw [inRange_num rfl hnw] at hin
      rw [hTr]
      simp only [tableBytes] at hapT
      omega
    intro p hp
    have h1 : (p.toNat < r0 - N ∨ r0 + 8 ≤ p.toNat) ∧ ¬ InRange T tableBytes p := by
      rcases id hp with ⟨l, hl, hin⟩ | hin | hin
      · exact key _ _ (hcs.1 l hl).2.2 (hct.lookups l hl) p hin
      · exact key _ _ hcs.2.2 hct.frob p hin
      · exact key _ _ hcs.2.1.2.1.2 (apart_symm hcs.2.1.2.2) p hin
    refine ⟨?_, h1.2⟩
    have h2 := H.constsOff p hp
    rw [hf56] at h2
    omega
  exact ⟨r0, t, rfl, ht, hTnw', hT, htop, hTap, hZ, hconst⟩

/-- None of these bytes is the runtime's at the call. -/
theorem _root_.ProverX64V3Clmul.Hints.OnceSite.byte (H : OnceSite C V S σ m) {p : BitVec 64} (hp : SiteByte m p) : ¬ σ.own p := by
  obtain ⟨r0, t, G⟩ := H.geo
  have hcs := H.consts
  have key : ∀ {a : BitVec 64} {n : Nat}, ConstArea σ m (onceStack S) a n → InRange a n p → ¬ σ.own p := fun h hin ↦ by
    have := h.2.2 _ hin
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  rcases hp with (⟨l, hl, hin⟩ | hin | hin) | ⟨h1, h2⟩ | hin
  · exact key (hcs.1 l hl).2.2 hin
  · exact key hcs.2.2 hin
  · exact key hcs.2.1.2.1.2 hin
  · have := G.sp
    have hN : onceStack S = S + closureFrame + 112 := rfl
    exact (G.zone p (by rw [hN]; omega) (by omega)).1
  · exact H.tab.1.2.1 p ⟨_, List.mem_singleton_self _, hin⟩

/-- **`TABLE`'s closure is at its entry `m1`** in the call from `m`. The runtime there may be another than the caller's. -/
theorem _root_.ProverX64V3Clmul.Hints.OnceSite.closure_pre (H : OnceSite C V S σ m) {rt1 : Runtime} {σ1 : RtState} {m1 : MachineData}
    {j : Nat} (hj : j ≤ onceFrame) (hrsp1 : rspOf m1 = rspOf m - BitVec.ofNat 64 j) (h16' : (rspOf m1).toNat % 16 = 8)
    (hrdi1 : reg m1 .rdi = reg m .rsi) (hdf1' : m1.df = false) (hTmap : Mapped m1.dmem (addrOf tableLabel) tableBytes)
    (hsame : ∀ p, ¬ onceFrameAt m p → ¬ InRange (addrOf tableLabel) tableBytes p → m1.dmem.get? p = m.dmem.get? p)
    (hrt1 : RtPre rt1 (S + closureFrame) σ1 m1) (hown : ∀ p, SiteByte m p → ¬ σ1.own p) :
    TableClosurePre rt1 S σ1 (rspOf m + 32#64) m1 := by
  obtain ⟨r0, t, G⟩ := H.geo
  have hcs := H.consts
  obtain ⟨⟨hTnw, -, hTgot⟩, -⟩ := H.tab
  set A := S + closureFrame with hA
  have hN : onceStack S = A + 112 := rfl
  set N := onceStack S with hNdef
  obtain ⟨hr0, ht, hTnw', hT, htop, hTap, hZ, hconst⟩ := G
  set T := addrOf tableLabel with hTdef
  have hf56 : ∀ p, InRange (rspOf m) 56 p ↔ r0 ≤ p.toNat ∧ p.toNat < r0 + 56 := fun p ↦ inRange_num hr0 htop
  have hTr : ∀ p, InRange T tableBytes p ↔ t ≤ p.toNat ∧ p.toNat < t + 664 := fun p ↦ inRange_num ht hTnw'
  have hTZ : ∀ p, InRange T tableBytes p → p.toNat < r0 - N ∨ r0 + 56 ≤ p.toNat := fun p hp ↦ by rw [hTr] at hp; omega
  have hT656T : ∀ p, InRange T (giantOff + 8) p → InRange T tableBytes p := fun p h ↦ by
    unfold InRange at h ⊢; simp only [giantOff, tableBytes] at h ⊢; omega
  have e24 : (rspOf m + BitVec.ofNat 64 24).toNat = r0 + 24 := by rw [toNat_add_of_lt (by omega), hr0]
  set slot := rspOf m + 32#64 with hslotdef
  have e32 : slot.toNat = r0 + 32 := by
    show (rspOf m + BitVec.ofNat 64 32).toNat = _
    rw [toNat_add_of_lt (by omega), hr0]
  have hslR : ∀ p, InRange slot 8 p ↔ r0 + 32 ≤ p.toNat ∧ p.toNat < r0 + 32 + 8 := fun p ↦ inRange_num e32 (by omega)
  have hj' : j ≤ 112 := hj
  rw [H.rsi] at hrdi1
  have hr1 : (rspOf m1).toNat = r0 - j := by rw [hrsp1, KeccakGkr.toNat_sub_of_le (by omega), hr0]
  have honceR : ∀ p, onceFrameAt m p → r0 - 112 ≤ p.toNat ∧ p.toNat < r0 := fun p hp ↦ by
    unfold onceFrameAt at hp
    rw [inRange_num (KeccakGkr.toNat_sub_of_le (by simp only [onceFrame]; omega)) (by simp only [onceFrame]; omega)] at hp
    simp only [onceFrame] at hp; omega
  have hag : ∀ p, (p.toNat < r0 - 112 ∨ r0 ≤ p.toNat) → ¬ InRange T tableBytes p → m1.dmem.get? p = m.dmem.get? p :=
    fun p h1 h2 ↦ hsame p (fun h ↦ by have := honceR p h; omega) h2
  have hagF : ∀ p, r0 ≤ p.toNat → p.toNat < r0 + 56 → m1.dmem.get? p = m.dmem.get? p := fun p h1 h2 ↦
    hag p (.inr h1) fun h ↦ by have := hTZ p h; omega
  have hwd1 : WordAt m1.dmem (rspOf m + 24#64) 8 slot.toNat := H.data.of_agree fun i hi ↦ hagF _
    (by rw [toNat_add_of_lt (by rw [e24]; omega), e24]; omega) (by rw [toNat_add_of_lt (by rw [e24]; omega), e24]; omega)
  have hws1 : WordAt m1.dmem slot 8 T.toNat := H.slot.of_agree fun i hi ↦ hagF _
    (by rw [toNat_add_of_lt (by rw [e32]; omega), e32]; omega) (by rw [toNat_add_of_lt (by rw [e32]; omega), e32]; omega)
  have hstk1 : (rspOf m1 - BitVec.ofNat 64 A).toNat = r0 - j - A := by rw [KeccakGkr.toNat_sub_of_le (by rw [hr1]; omega), hr1]
  have hslZ : ∀ p, InRange slot 8 p → ¬ σ1.own p := fun p hp ↦ by rw [hslR] at hp; exact hown p (.inr (.inl (by omega)))
  have h8 : r0 - j - A + (A + 8) ≤ r0 + 8 := num_top (by omega) hj'
  refine ⟨hrt1, hdf1', h16', consts_move (fun p hp ↦ hown p (.inl hp)) (HintsConsts.of_agree hcs (fun p hp ↦ hag p (by have := (hconst p hp).1; omega) (hconst p hp).2) (by rw [hr0]; exact hT)
      (by rw [hr1]; exact num_le hT hj') (by rw [hr0, hr1]; exact num_low hj') (by rw [hr0, hr1]; exact Nat.sub_le _ _)), by rw [hrdi1]; exact hwd1, hws1,
    fun p ⟨r, hr, hin⟩ ↦ by rw [List.mem_singleton] at hr; subst hr; exact hslZ p hin,
    fun l hl i hi hin ↦ H.frameGot l hl i hi (by rw [hslR] at hin; rw [hf56]; omega),
    hTmap, ⟨?_, ?_⟩,
    fun p ⟨r, hr, hin⟩ ↦ by rw [List.mem_singleton] at hr; subst hr; exact hown p (.inr (.inr hin)),
    fun l hl i hi hin ↦ hTgot l hl i hi (hT656T _ hin), ?_⟩
  · intro r hr
    simp only [stackRegion, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · unfold NoWrap; rw [hstk1]; exact Nat.le_trans h8 (by omega)
    · unfold NoWrap; rw [hrdi1, e24]; omega
    · unfold NoWrap; rw [e32]; omega
    · exact hTnw
  · have hdN : (reg m1 .rdi).toNat = r0 + 24 := by rw [hrdi1, e24]
    refine .cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_)
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      unfold Apart
      rw [show (stackRegion m1 (S + closureFrame)).1.toNat = r0 - j - A from hstk1,
        show (stackRegion m1 (S + closureFrame)).2 = A + 8 from rfl]
      rcases he with rfl | rfl | rfl
      · rw [hdN]; exact .inl (Nat.le_trans h8 (Nat.add_le_add_left (by decide) _))
      · rw [e32]; exact .inl (Nat.le_trans h8 (Nat.add_le_add_left (by decide) _))
      · rw [← hTdef, ht]
        exact hTap.symm.imp (fun h ↦ Nat.le_trans h8 (Nat.le_trans (Nat.add_le_add_left (by decide) _) h))
          fun h ↦ Nat.le_trans h (num_low hj')
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      unfold Apart
      rw [hdN]
      rcases he with rfl | rfl
      · rw [e32]; omega
      · rw [← hTdef, ht]; simp only [tableBytes]; omega
    · rw [List.mem_singleton] at he; subst he
      unfold Apart; rw [e32, ← hTdef, ht]; simp only [tableBytes]; omega
  · -- The constants: apart from the slot and from `TABLE`.
    have hoff : ∀ (a : BitVec 64) (n : Nat), 0 < n → NoWrap a n → (∀ q, InRange a n q → ConstByte q) →
        ∀ r ∈ [(slot, 8), (addrOf tableLabel, giantOff + 8)], Apart a n r.1 r.2 := by
      intro a n hn hnw hc r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact apart_of_notIn (n' := 8) hn (by decide) hnw fun i hi hin ↦ by
          have h1 := (hconst _ (hc _ hin)).1
          rw [toNat_add_of_lt (by rw [e32]; omega), e32] at h1
          omega
      · exact apart_of_notIn (n' := giantOff + 8) hn (by decide) hnw fun i hi hin ↦
          (hconst _ (hc _ hin)).2 (hT656T _ (inRange_off0 hi))
    intro r hr
    exact ⟨fun l hl ↦ hoff _ 16 (by decide) (hcs.1 l hl).2.2.1 (fun q hq ↦ .inl ⟨l, hl, hq⟩) r hr,
      hoff _ 6144 (by decide) hcs.2.2.1 (fun q hq ↦ .inr (.inl hq)) r hr,
      hoff _ 8 (by decide) hcs.2.1.2.1.2.1 (fun q hq ↦ .inr (.inr hq)) r hr⟩

/-- The closure's stack is below its entry's RSP. -/
theorem _root_.ProverX64V3Clmul.Hints.OnceSite.closure_scratch (H : OnceSite C V S σ m) {r0 : Nat} (hr0 : (rspOf m).toNat = r0) {m1 : MachineData}
    {j : Nat} (hj : j ≤ 112) (hrsp1 : rspOf m1 = rspOf m - BitVec.ofNat 64 j) :
    ∀ p, scratch m1 (S + closureFrame) p → r0 - j - (S + closureFrame) ≤ p.toNat ∧ p.toNat < r0 - j := by
  intro p hp
  have hT : S + closureFrame + 112 ≤ (rspOf m).toNat := H.rt.1.1
  have hr1 : (rspOf m1).toNat = r0 - j := by rw [hrsp1, KeccakGkr.toNat_sub_of_le (by omega), hr0]
  rwa [scratch_iff (by rw [hr1, ← hr0]; exact num_le hT hj), hr1] at hp

/-- **The closure leaves `Once::call`'s frame and the word**: from its entry's RSP to the return address of the call, and `TABLE`'s
`Once` word, its run from `m1` to `m2` writes nothing. -/
theorem _root_.ProverX64V3Clmul.Hints.OnceSite.closure_frame (H : OnceSite C V S σ m) {rt1 : Runtime} {σ1 σ2 : RtState} {m1 m2 : MachineData}
    {j : Nat} (hj : j ≤ onceFrame) (hrsp1 : rspOf m1 = rspOf m - BitVec.ofNat 64 j) (hown : ∀ p, SiteByte m p → ¬ σ1.own p)
    (hmap : ∀ p : BitVec 64, ((rspOf m).toNat - 112 ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8) ∨ InRange (addrOf tableLabel) tableBytes p →
      (m1.dmem.get? p).isSome)
    (hpost : RtPost rt1 (S + closureFrame) σ1 σ2 (fun p ↦ InRange (rspOf m + 32#64) 8 p ∨ InRange (addrOf tableLabel) (giantOff + 8) p) m1 m2) :
    ∀ p, InRange (rspOf m1) ((rspOf m - rspOf m1).toNat + 8) p ∨ InRange (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 p →
      m2.dmem.get? p = m1.dmem.get? p := by
  obtain ⟨r0, t, hr0, ht, hTnw', hT, htop, hTap, hZ, -⟩ := H.geo
  have hj' : j ≤ 112 := hj
  have hs := H.closure_scratch hr0 hj' hrsp1
  have hN : onceStack S = S + closureFrame + 112 := rfl
  rw [hN] at hT hTap hZ
  generalize S + closureFrame = A at *
  set T := addrOf tableLabel with hTdef
  set slot := rspOf m + 32#64 with hslotdef
  have e32 : slot.toNat = r0 + 32 := by rw [hslotdef, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, toNat_add_of_lt (by omega), hr0]
  have hslR : ∀ p, InRange slot 8 p ↔ r0 + 32 ≤ p.toNat ∧ p.toNat < r0 + 32 + 8 := fun p ↦ inRange_num e32 (by omega)
  have hTr : ∀ p, InRange T tableBytes p ↔ t ≤ p.toNat ∧ p.toNat < t + 664 := fun p ↦ inRange_num ht hTnw'
  have hwN : (T + BitVec.ofNat 64 onceOff).toNat = t + 656 := by
    rw [toNat_add_of_lt (by rw [ht]; simp only [onceOff]; omega), ht]
  have hWR : ∀ p, InRange (T + BitVec.ofNat 64 onceOff) 4 p ↔ t + 656 ≤ p.toNat ∧ p.toNat < t + 656 + 4 :=
    fun p ↦ inRange_num hwN (by omega)
  have hT656 : ∀ p, InRange T (giantOff + 8) p ↔ t ≤ p.toNat ∧ p.toNat < t + 656 :=
    fun p ↦ inRange_num ht (by simp only [giantOff]; omega)
  have hr1 : (rspOf m1).toNat = r0 - j := by rw [hrsp1, KeccakGkr.toNat_sub_of_le (by omega), hr0]
  have hjN : (rspOf m - rspOf m1).toNat = j := by
    rw [hrsp1, sub_sub_self64, BitVec.toNat_ofNat]; omega
  intro p hp
  rw [hjN, inRange_num hr1 (by omega), hWR] at hp
  -- The byte is not the runtime's, and is data memory at `m1`.
  have hp' : ¬ σ1.own p ∧ (m1.dmem.get? p).isSome := by
    rcases hp with hp | hp
    · exact ⟨hown p (.inr (.inl (by omega))), hmap p (.inl (by omega))⟩
    · have hin : InRange T tableBytes p := (hTr p).2 (by omega)
      exact ⟨hown p (.inr (.inr hin)), hmap p (.inr hin)⟩
  refine (Frame.of_post hpost).get_eq hp'.1 (fun h ↦ ?_) (fun h ↦ ?_) hp'.2
  · have := hs p h; omega
  · rcases h with h | h
    · rw [hslR] at h; omega
    · rw [hT656] at h; omega

end

end ProverX64V3Clmul.Hints.Init
