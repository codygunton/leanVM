module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Kit

/-!
# `Mem::spread` (x86-64): the run's invariant across writes and the runtime's calls

- `SCtx.Pre.sinv0`: the invariant at the call, no block of `spread`'s own;
- `SInv.write`: writes on the call's stack, in `spread`'s own blocks and in the result;
- `SInv.alloc`: `malloc`'s new block, now `spread`'s own;
- `SInv.free`: `free` of one of `spread`'s own blocks;
- `SCtx.Pre.within`: a callee's stack, RSP between the frame's base and the entry's, inside the call's.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame apart_of_pairwise not_inRange_of_apart' isNone_of_kept
  not_isNone_of_isSome scratchRet_iff scratch_iff toNat_sub_of_le toNat_add_of_lt)
open ProverX64V3Clmul.Execute.SegWalk (base_off handed_byte not_own_of_live inRange_of_lt
  mem_tableNew errBytes)
open ProverAsm.Model.Hints (babyTable)

public section

variable [Kraken.Labels] {c : SCtx} {s : St} {tmp : List Region} {m m' : MachineData}

/-- **A callee's stack inside the call's**, RSP between the frame's base and the entry's. -/
theorem SCtx.Pre.within (hP : c.Pre) (h1 : (rspOf c.m0).toNat - 352 ≤ (rspOf m).toNat)
    (h2 : (rspOf m).toNat ≤ (rspOf c.m0).toNat) :
    (∀ p, scratchRet m c.S p → scratchRet c.m0 c.T p) ∧
      ∀ p, scratch m c.S p → scratch c.m0 c.T p := by
  have hT := hP.1.rt.1.1
  have htop := hP.1.rt.1.2.1
  have e : c.T = c.S + 352 := rfl
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [scratchRet_iff (by omega) (by omega)] at hp
    rw [scratchRet_iff hT htop]
    omega
  · rw [scratch_iff (by omega)] at hp
    rw [scratch_iff hT]
    omega

/-- **The `Mem`'s footprint and `TABLE`'s memory**: not the runtime's, data memory. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemHeld.foot_ok' {σ : RtState} {d : DataMem} {ma : BitVec 64} {hm : MemHdrs}
    {x : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow} {tb : Option GPowHdr}
    (H : MemHeld σ d ma hm x tb) (hla : LiveApart σ d) {p : BitVec 64}
    (hp : memFoot ma hm x p ∨ TableMem tb p) : ¬ σ.own p ∧ (d.get? p).isSome := by
  rcases hp with (⟨r, hr, hpr⟩ | ⟨h0, hpr⟩) | hpr
  · refine ⟨H.notOwned p ⟨r, hr, hpr⟩, ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact isSome_of_mapped' H.mapped hpr
    · exact isSome_of_mapped' (H.live r hr').2.1 hpr
  · obtain ⟨hw1, hw2⟩ := links_words H.full
    obtain ⟨-, hby, hno, -, -⟩ := H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
    refine ⟨hno p ⟨_, List.mem_singleton_self _, hpr⟩, ?_⟩
    have := hby (p - hm.ctrl).toNat (by simpa [InRange] using hpr)
    rw [add_sub_toNat'] at this
    rw [this]
    rfl
  · have ht := H.table
    rcases hpr with hpr | ⟨g, rfl, b, hb, hpb⟩
    · exact ⟨ht.2.2.1 p ⟨_, List.mem_singleton_self _, hpr⟩, isSome_of_mapped' ht.1 hpr⟩
    · obtain ⟨hl, hbm, -⟩ := ht.2.2.2.2.2.2.2.1 b hb
      exact ⟨fun ho ↦ hla.1 b hl _ hpb (by rwa [add_sub_toNat']), isSome_of_mapped' hbm hpb⟩

/-- **A block of `spread`'s own** is off the `Mem`'s footprint and `TABLE`'s memory. -/
theorem SInv.tmp_off (h : SInv c s tmp m) (hP : c.Pre) {b : Region} (hb : b ∈ tmp) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬ memFoot c.ma s.hm s.x p ∧ ¬ TableMem s.tb p := by
  have hla := h.step.frame.2.2.1
  obtain ⟨hbl, -, hbap⟩ := h.tmpLive b hb
  have hbnw : NoWrap b.1 b.2 := (hla.2.2 b hbl).2.1
  have hsrc : c.Src p := h.src hP (List.mem_append_right _ hb) hp
  have H := h.held
  refine ⟨?_, ?_⟩
  · rintro (⟨r, hr, hpr⟩ | ⟨h0, hpr⟩)
    · exact not_inRange_of_apart' hbnw (H.disj.1 r hr) (hbap r hr) hp hpr
    · obtain ⟨h00, hctrl⟩ := h.mask h0
      rw [hctrl] at hpr
      have H0 := hP.1.held
      obtain ⟨hw1, hw2⟩ := links_words H0.full
      obtain ⟨hnwc, hby, hno, -, hap⟩ := H0.empty.1 c.hm0.ctrl hw1 (by rw [← h00]; exact hw2)
      refine src_not_ext (hno p ⟨_, List.mem_singleton_self _, hpr⟩) ?_ (fun ⟨r, hr, hpr'⟩ ↦
        not_inRange_of_apart' hnwc (H0.disj.1 r (List.mem_cons_of_mem _ hr))
          (hap r (List.mem_cons_of_mem _ hr)) hpr hpr') hsrc
      have := hby (p - c.hm0.ctrl).toNat (by simpa [InRange] using hpr)
      rw [add_sub_toNat'] at this
      rw [this]
      rfl
  · obtain ⟨hT, hTb⟩ := h.tmpTable b hb
    have ht := H.table
    rintro (hpr | ⟨g, hg, b', hb', hpb'⟩)
    · exact not_inRange_of_apart' hbnw ht.2.1 hT hp hpr
    · rw [hg] at ht
      exact not_inRange_of_apart' hbnw (ht.2.2.2.2.2.2.2.1 b' hb').2.2 (hTb g hg b' hb') hp hpb'

/-- **A byte `spread` writes**, on the call's stack, in a block of its own or in the result: one a
run may write, not the runtime's, off the `Mem`'s footprint, `TABLE`'s memory and the GOT. -/
theorem SInv.wbyte (h : SInv c s tmp m) (hP : c.Pre) {p : BitVec 64}
    (hp : scratch c.m0 c.T p ∨ InRegions tmp p ∨ InRange c.out errBytes p) :
    (c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.B0 p ∨ c.W p) ∧ ¬ s.σ.own p ∧
      ¬ memFoot c.ma s.hm s.x p ∧ ¬ TableMem s.tb p ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
  have hla := h.step.frame.2.2.1
  have hgs := h.step.frame.2.2.2.2.2.1
  rcases hp with hp | ⟨b, hb, hpb⟩ | hp
  · obtain ⟨hno, -, -, hf, ht⟩ := h.stack_off hP (scratchRet_of_scratch hp)
    exact ⟨.inr (.inr (.inr (.inl hp))), hno, hf, ht, fun l hl i hi e ↦
      hP.1.rt.2.2.2.2.2 l hl i hi (e ▸ scratchRet_of_scratch hp)⟩
  · obtain ⟨hbl, -, -⟩ := h.tmpLive b hb
    obtain ⟨hf, ht⟩ := h.tmp_off hP hb hpb
    have hsrc := h.src hP (List.mem_append_right _ hb) hpb
    refine ⟨?_, not_own_of_live hla hbl hpb, hf, ht, fun l hl i hi e ↦
      hgs.2.1 b hbl l hl i hi (e ▸ hpb)⟩
    rcases hsrc.1 with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h1))
  · obtain ⟨hom, honw, hoown, hogot, hoap⟩ := hP.2.1
    have hext : ∀ i < errBytes, ¬ c.Src (c.out + BitVec.ofNat 64 i) := hP.notSrc honw hom
      (fun i hi ho ↦ hoown _ ⟨_, List.mem_singleton_self _, inRange_of_lt _ hi⟩ ho)
      (fun r hr ↦ (hP.2.2.2.1 r (List.mem_cons_of_mem _ hr)).1)
    have hsnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.T) (c.T + 8) :=
      Calib.frame_noWrap hP.1.rt.1
    have hnsr : ¬ scratchRet c.m0 c.T p := not_inRange_of_apart' honw hsnw hoap hp
    have hno0 : ¬ c.σ0.own p := hoown p ⟨_, List.mem_singleton_self _, hp⟩
    have hmap : (c.m0.dmem.get? p).isSome := isSome_of_mapped' hom hp
    have hB : ¬ InRegions c.B0 p := fun hB ↦ hext _ hp (by
      rw [base_off]; exact ⟨.inr (.inr hB), hnsr⟩)
    · refine ⟨.inr (.inr (.inr (.inr (.inr hp)))), h.notOwn hno0 hmap hB, ?_, ?_,
        fun l hl i hi e ↦ hogot l hl i hi (e ▸ hp)⟩
      · rintro (⟨r, hr, hpr⟩ | ⟨h0, hpr⟩)
        · have := h.apart_mem (by show 0 < errBytes; decide) honw hext (fun r hr ↦ (hP.2.2.2.1 r hr).1) r hr
          exact not_inRange_of_apart' honw (h.held.disj.1 r hr) this hp hpr
        · obtain ⟨h00, hctrl⟩ := h.mask h0
          rw [hctrl] at hpr
          have H0 := hP.1.held
          obtain ⟨hw1, hw2⟩ := links_words H0.full
          obtain ⟨hnwc, -⟩ := H0.empty.1 c.hm0.ctrl hw1 (by rw [← h00]; exact hw2)
          exact not_inRange_of_apart' hnwc honw (hP.2.2.2.2.2.2.1 h00) hpr hp
      · have hT := h.tableOff (by show 0 < errBytes; decide) honw hext hP.2.2.2.2.1
        obtain ⟨hTa, hTb⟩ := hT _ List.mem_cons_self
        have ht := h.held.table
        rintro (hpr | ⟨g, hg, b, hb, hpb⟩)
        · exact not_inRange_of_apart' honw ht.2.1 hTa hp hpr
        · rw [hg] at ht
          exact not_inRange_of_apart' honw (ht.2.2.2.2.2.2.2.1 b hb).2.2 (hTb g hg b hb) hp hpb

/-- **`spread`'s writes** (on the call's stack, in its own blocks, in the result) keep the
invariant. -/
theorem SInv.write (h : SInv c s tmp m) (hP : c.Pre) {W' : BitVec 64 → Prop}
    (hW' : ∀ p, W' p → scratch c.m0 c.T p ∨ InRegions tmp p ∨ InRange c.out errBytes p)
    (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem W') (hdf : m'.df = false) :
    SInv c s tmp m' := by
  have hok : ∀ p, W' p → (c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.B0 p ∨ c.W p) ∧
      ¬ s.σ.own p ∧ ¬ memFoot c.ma s.hm s.x p ∧ ¬ TableMem s.tb p ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i :=
    fun p hp ↦ h.wbyte hP (hW' p hp)
  have hagree : ∀ p, memFoot c.ma s.hm s.x p ∨ TableMem s.tb p → m'.dmem.get? p = m.dmem.get? p :=
    fun p hp ↦ hw p fun hs ↦ by
      rcases hp with hp | hp
      · exact (hok p hs).2.2.1 hp
      · exact (hok p hs).2.2.2.1 hp
  refine ⟨h.step.write hk hw (fun p hp ↦ (hok p hp).1) (fun p hp ↦ (hok p hp).2.1)
    (fun l hl i hi hs ↦ (hok _ hs).2.2.2.2 l hl i hi rfl),
    h.held.frame hagree (fun b hb ↦ (h.held.live b hb).1) h.held.tableLive
      (fun b hb hb' ↦ absurd hb hb') (G := fun _ ↦ False) (fun p hp ↦ .inl hp) (fun _ h ↦ h.elim),
    fun i hi ↦ ?_, h.mask, h.tmpLive, h.tmpApart, h.tmpTable, hdf, h.g⟩
  exact (hagree _ (.inl (.inl ⟨_, List.mem_cons_self, inRange_of_lt _ (by
    unfold memBytes; rcases hi with hi | hi | hi <;> omega)⟩))).trans (h.kept i hi)

/-- **No write**: the same memory and direction flag keep the invariant. -/
theorem SInv.of_same (h : SInv c s tmp m) (hP : c.Pre) (hd : m'.dmem = m.dmem)
    (hdf : m'.df = m.df) : SInv c s tmp m' :=
  h.write hP (W' := fun _ ↦ False) (fun _ h ↦ h.elim) (fun p hp ↦ by rw [hd]; exact hp)
    (fun p _ ↦ by rw [hd]) (hdf.trans h.df)

/-- **The invariant at the call**: no run yet, no block of `spread`'s own. -/
theorem SCtx.Pre.sinv0 (hP : c.Pre) : SInv c ⟨c.σ0, c.hm0, c.x0, c.tb0⟩ [] c.m0 := by
  have P := hP.1
  refine ⟨(BStep.of_writes (W := fun _ ↦ False) P.rt.2.1 P.rt.2.2.1 P.rt.2.2.2.2.1
    (fun b hb ↦ (P.held.live b hb).1) (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ h ↦ h.elim)
    (fun _ _ _ _ h ↦ h) (fun b ↦ by simp)).mono (fun _ h ↦ h.elim) (fun b ↦ Iff.rfl), P.held,
    fun _ _ ↦ rfl, fun h0 ↦ ⟨h0, rfl⟩, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil,
    fun _ h ↦ absurd h List.not_mem_nil, P.df, rfl⟩

omit [Kraken.Labels] in
/-- **A handed block is apart** from a range of data memory that was not the runtime's. -/
theorem handed_apart {S : Nat} {σ σ' : RtState} {m0 m1 : MachineData} {p : BitVec 64} {n : Nat}
    (hh : Handed S σ σ' (fun _ ↦ False) m0 m1 p n) (hn : 0 < n) {a : BitVec 64} {k : Nat}
    (hk : 0 < k) (hanw : NoWrap a k)
    (hno : ∀ q, InRange a k q → ¬ σ.own q ∧ (m0.dmem.get? q).isSome) : Apart a k p n :=
  apart_of_notIn hk hn hanw fun i hi hin ↦ by
    obtain ⟨ho, hm⟩ := hno _ hin
    rcases (hh.2.2 i hi).1 with h1 | h1 | h1
    · exact ho h1
    · exact not_isNone_of_isSome hm h1
    · exact h1

/-- **`malloc`'s new block**, `spread`'s own from now. -/
theorem SInv.alloc (h : SInv c s tmp m) (hP : c.Pre)
    (hsubR : ∀ p, scratchRet m c.S p → scratchRet c.m0 c.T p)
    (hsub : ∀ p, scratch m c.S p → scratch c.m0 c.T p) {σ' : RtState} {p : BitVec 64} {n : Nat}
    (hpost : RtPost c.rt c.S s.σ σ' (fun _ ↦ False) m m')
    (hh : Handed c.S s.σ σ' (fun _ ↦ False) m m' p n) (hl : σ'.live = (p, n) :: s.σ.live)
    (hn : 0 < n) (hdf : m'.df = false) :
    SInv c { s with σ := σ' } (tmp ++ [(p, n)]) m' := by
  have hla := h.step.frame.2.2.1
  have H := h.held
  have hB := h.bheld
  have hfr : Frame c.rt s.σ σ' (scratch m c.S) (fun _ ↦ False) m m' := Frame.of_post hpost
  have hkeep : ∀ b, b ∈ s.σ.live → b ∈ σ'.live := fun b hb ↦ by rw [hl]; exact List.mem_cons_of_mem _ hb
  -- The new block is apart from data memory the runtime did not own.
  have hap : ∀ a k, 0 < k → NoWrap a k → (∀ q, InRange a k q → ¬ s.σ.own q ∧ (m.dmem.get? q).isSome) →
      Apart p n a k := fun a k hk hanw hno ↦ apart_symm (handed_apart hh hn hk hanw hno)
  have hlivebyte : ∀ b ∈ s.σ.live, ∀ q, InRange b.1 b.2 q → ¬ s.σ.own q ∧ (m.dmem.get? q).isSome :=
    fun b hb q hq ↦ ⟨not_own_of_live hla hb hq, isSome_of_mapped' (hla.2.2 b hb).1 hq⟩
  have hapl : ∀ b ∈ s.σ.live, 0 < b.2 → Apart p n b.1 b.2 := fun b hb hpos ↦
    hap _ _ hpos (hla.2.2 b hb).2.1 (hlivebyte b hb)
  have hfoot : ∀ q, memFoot c.ma s.hm s.x q ∨ TableMem s.tb q → m'.dmem.get? q = m.dmem.get? q := by
    intro q hq
    obtain ⟨ho, hmap⟩ := H.foot_ok' hla hq
    refine hfr.get_eq ho (fun hs ↦ ?_) id hmap
    have := h.stack_off hP (hsubR q (scratchRet_of_scratch hs))
    rcases hq with hq | hq
    · exact this.2.2.2.1 hq
    · exact this.2.2.2.2 hq
  -- The `Mem`'s regions: data memory, not the runtime's.
  have hreg : ∀ r ∈ memRegions c.ma s.hm s.x, ∀ q, InRange r.1 r.2 q →
      ¬ s.σ.own q ∧ (m.dmem.get? q).isSome := fun r hr q hq ↦
    H.foot_ok' hla (.inl (.inl ⟨r, hr, hq⟩))
  have hrpos : ∀ r ∈ memRegions c.ma s.hm s.x, 0 < r.2 := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · show 0 < memBytes; decide
    · exact H.pos r hr
  have hnewM : ∀ q, InRange p n q → ¬ InRange c.ma memBytes q := fun q hq hqm ↦ by
    have := hap _ _ (by show 0 < memBytes; decide) (H.disj.1 _ List.mem_cons_self)
      (hreg _ List.mem_cons_self)
    exact not_inRange_of_apart' hh.2.1 (H.disj.1 _ List.mem_cons_self) this hq hqm
  have held' : MemHeld σ' m'.dmem c.ma s.hm s.x s.tb :=
    H.frame hfoot (fun b hb ↦ hkeep b (H.live b hb).1)
      (fun g hg b hb ↦ hkeep b (H.tableLive g hg b hb))
      (fun b hb hb' ↦ by
        rw [hl] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hnewM
        · exact absurd hb hb')
      (G := fun _ ↦ False) hpost.2.2.2.2.1 (fun _ h ↦ h.elim)
  have hpB : (p, n) ∉ s.hm.blocks s.x ++ tmp := fun hpB ↦ by
    have hpl : (p, n) ∈ s.σ.live := (hB.live _ hpB).1
    have := hapl _ hpl hn
    dsimp only [Apart] at this
    omega
  have hs2 := BStep.of_alloc (tb := s.tb) (fun b hb ↦ (hB.live b hb).1) hpost hh hl
  have hh2 : BHeld σ' m'.dmem (s.hm.blocks s.x ++ tmp ++ [(p, n)]) s.tb := by
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun g hg b hb ↦ ?_⟩
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨h1, h2, h3⟩ := hB.live b hb
        exact ⟨hkeep b h1, (hfr.2.2.1.2.2 b (hkeep b h1)).1, h3⟩
      · rw [List.mem_singleton.mp hb]
        exact ⟨by rw [hl]; exact List.mem_cons_self, hh.1, hh.2.1⟩
    · rcases List.mem_append.mp hb with hb | hb
      · exact hB.pos b hb
      · rw [List.mem_singleton.mp hb]; exact hn
    · obtain ⟨h1, h2, h3⟩ := hB.table g hg b hb
      refine ⟨hkeep b h1, h2, fun hb' ↦ ?_⟩
      rcases List.mem_append.mp hb' with hb' | hb'
      · exact h3 hb'
      · rw [List.mem_singleton] at hb'
        subst hb'
        have := hapl _ h1 h2
        dsimp only [Apart] at this
        omega
  have hstep := (BStep.trans hP.1.rt.2.2.1 hP.1.held.live h.step hB hs2 hh2
    fun q hq _ ↦ hP.stack0 hq).mono (fun q hq ↦ hq.elim id fun hq ↦ .inl (hsub q hq))
      (B' := s.hm.blocks s.x ++ (tmp ++ [(p, n)])) (fun b ↦ by simp only [List.append_assoc])
  refine ⟨hstep, held', fun i hi ↦ (hfoot _ (.inl (.inl ⟨_, List.mem_cons_self,
    inRange_of_lt _ (by unfold memBytes; rcases hi with hi | hi | hi <;> omega)⟩))).trans
      (h.kept i hi), h.mask, fun b hb ↦ ?_, ?_, ?_, hdf, h.g⟩
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨h1, h2, h3⟩ := h.tmpLive b hb
      exact ⟨hkeep b h1, h2, h3⟩
    · rw [List.mem_singleton.mp hb]
      refine ⟨by rw [hl]; exact List.mem_cons_self, hn, fun r hr ↦ ?_⟩
      exact hap _ _ (hrpos r hr) (H.disj.1 r hr) (hreg r hr)
  · refine List.pairwise_append.mpr ⟨h.tmpApart, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton.mp hb]
    obtain ⟨h1, h2, -⟩ := h.tmpLive a ha
    exact apart_symm (hapl a h1 h2)
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h.tmpTable r hr
    · rw [List.mem_singleton.mp hr]
      have ht := H.table
      refine ⟨hap _ _ (by show 0 < tableBytes; decide) ht.2.1 fun q hq ↦
        ⟨ht.2.2.1 q ⟨_, List.mem_singleton_self _, hq⟩, isSome_of_mapped' ht.1 hq⟩,
        fun g hg b hb ↦ ?_⟩
      rw [hg] at ht
      obtain ⟨hbl, -, -⟩ := ht.2.2.2.2.2.2.2.1 b hb
      exact hapl b hbl (babyBlocksPos g ht.2.2.2.2.2.1.2.1 b hb)

/-- **`free` of a block of `spread`'s own**, which the runtime takes back. -/
theorem SInv.free (h : SInv c s tmp m) (hP : c.Pre)
    (hsubR : ∀ p, scratchRet m c.S p → scratchRet c.m0 c.T p)
    (hsub : ∀ p, scratch m c.S p → scratch c.m0 c.T p) {b : Region} (hb : b ∈ tmp)
    {σ' : RtState} (hpost : RtPostRel c.rt c.S s.σ σ' (InRange b.1 b.2) (InRange b.1 b.2) m m')
    (hl : σ'.live = s.σ.live.erase b) (hdf : m'.df = false) :
    SInv c { s with σ := σ' } (tmp.erase b) m' := by
  have hla := h.step.frame.2.2.1
  have H := h.held
  have hB := h.bheld
  obtain ⟨hbl, hbpos, hbap⟩ := h.tmpLive b hb
  have hfr : Frame c.rt s.σ σ' (scratch m c.S) (InRange b.1 b.2) m m' :=
    Frame.of_postRel hpost fun _ ↦ id
  have hkeep : ∀ b', b' ∈ s.σ.live → b' ≠ b → b' ∈ σ'.live := fun b' h1 h2 ↦ by
    rw [hl]; exact (List.mem_erase_of_ne h2).2 h1
  have hnd : b ∉ s.σ.live.erase b := not_mem_erase_self hla.2.1 hbpos
  have hbM : b ∉ s.hm.blocks s.x := fun hbM ↦ by
    have := hbap b (List.mem_cons_of_mem _ hbM)
    unfold Apart at this
    omega
  have hbT : b ∉ tmp.erase b := not_mem_erase_self h.tmpApart hbpos
  have hsub' : ∀ b', b' ∈ s.hm.blocks s.x ++ tmp.erase b ↔
      b' ∈ s.hm.blocks s.x ++ tmp ∧ b' ≠ b := fun b' ↦ by
    simp only [List.mem_append]
    constructor
    · rintro (h1 | h1)
      · exact ⟨.inl h1, fun e ↦ hbM (e ▸ h1)⟩
      · exact ⟨.inr (List.mem_of_mem_erase h1), fun e ↦ hbT (e ▸ h1)⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact .inl h1
      · exact .inr ((List.mem_erase_of_ne h2).2 h1)
  have hfoot : ∀ q, memFoot c.ma s.hm s.x q ∨ TableMem s.tb q → m'.dmem.get? q = m.dmem.get? q := by
    intro q hq
    obtain ⟨ho, hmap⟩ := H.foot_ok' hla hq
    refine hfr.get_eq ho (fun hs ↦ ?_) (fun hin ↦ ?_) hmap
    · have := h.stack_off hP (hsubR q (scratchRet_of_scratch hs))
      rcases hq with hq | hq
      · exact this.2.2.2.1 hq
      · exact this.2.2.2.2 hq
    · have := h.tmp_off hP hb hin
      rcases hq with hq | hq
      · exact this.1 hq
      · exact this.2 hq
  have hTne : ∀ g, s.tb = some g → ∀ b' ∈ g.blocks babyTable, b' ≠ b := fun g hg b' hb' e ↦ by
    have := (h.tmpTable b hb).2 g hg b' hb'
    rw [e] at this
    unfold Apart at this
    omega
  have held' : MemHeld σ' m'.dmem c.ma s.hm s.x s.tb :=
    H.frame hfoot (fun b' hb' ↦ hkeep b' (H.live b' hb').1 fun e ↦ hbM (e ▸ hb'))
      (fun g hg b' hb' ↦ hkeep b' (H.tableLive g hg b' hb') (hTne g hg b' hb'))
      (fun b' hb' hb'' ↦ absurd (by rw [hl] at hb'; exact List.mem_of_mem_erase hb') hb'')
      (G := InRange b.1 b.2) hpost.2.2.2.2.1 (fun q hq ↦ h.tmp_off hP hb hq)
  have hs2 := BStep.of_free (tb := s.tb) (B' := s.hm.blocks s.x ++ tmp.erase b)
    (fun b' hb' ↦ (hB.live b' hb').1) hpost hl (List.mem_append_right _ hb) hnd hsub'
  have hh2 : BHeld σ' m'.dmem (s.hm.blocks s.x ++ tmp.erase b) s.tb := by
    refine ⟨fun b' hb' ↦ ?_, fun b' hb' ↦ hB.pos b' ((hsub' b').1 hb').1, fun g hg b' hb' ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := (hsub' b').1 hb'
      obtain ⟨l1, l2, l3⟩ := hB.live b' h1
      exact ⟨hkeep b' l1 h2, (hfr.2.2.1.2.2 b' (hkeep b' l1 h2)).1, l3⟩
    · obtain ⟨h1, h2, h3⟩ := hB.table g hg b' hb'
      exact ⟨hkeep b' h1 (hTne g hg b' hb'), h2, fun h4 ↦ h3 ((hsub' b').1 h4).1⟩
  have hstep := (BStep.trans hP.1.rt.2.2.1 hP.1.held.live h.step hB hs2 hh2
    fun q hq _ ↦ hP.stack0 hq).mono (fun q hq ↦ hq.elim id fun hq ↦ .inl (hsub q hq))
      (fun b' ↦ Iff.rfl)
  refine ⟨hstep, held', fun i hi ↦ (hfoot _ (.inl (.inl ⟨_, List.mem_cons_self,
    inRange_of_lt _ (by unfold memBytes; rcases hi with hi | hi | hi <;> omega)⟩))).trans
      (h.kept i hi), h.mask, fun b' hb' ↦ ?_, List.Pairwise.sublist List.erase_sublist h.tmpApart,
    fun r hr ↦ h.tmpTable r (List.mem_of_mem_erase hr), hdf, h.g⟩
  have hne : b' ≠ b := fun e ↦ hbT (e ▸ hb')
  obtain ⟨h1, h2, h3⟩ := h.tmpLive b' (List.mem_of_mem_erase hb')
  exact ⟨hkeep b' h1 hne, h2, h3⟩

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
