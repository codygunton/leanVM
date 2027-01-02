module

public import ProverX64V3Clmul.Hints.Insert.GrowCtx
public import ProverX64V3Clmul.Hints.Insert.Room
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Index::insert`'s growth: `malloc` (x86-64)

`mal_edge`: from the entry walk's call of `malloc(32 n)`, the machine reaches `28` (`mC`) with the
slot count in ghost 21 and, when `malloc` handed out a block (ghost 29), the growth's context with
the block tracked and the `Index` as at the entry (`PM`).
-/

namespace ProverX64V3Clmul.Hints.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Hints
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.KeccakGkr LeanVM.Parameters
open ProverX64V3Clmul.Execute.IndexInsert

set_option Elab.async false

@[expose] public section

/-- The live blocks after the growth's allocations so far: `add` handed out, `rem` taken back. -/
abbrev LS (σ : RtState) (rem add : List Region) : RtState → Prop := fun σc ↦ LiveSwap σ σc rem add

/-- At `28`, after `malloc(32 n)`. -/
def PM [Host] (rt : Runtime) (S : Nat) (σ : RtState) (hc : IndexHdr) (t : Index)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BasePre rt S σ hc t m0 ∧ g 21 = BitVec.ofNat 64 t.slots.size ∧ t.slots.size < 2 ^ 58 ∧ d.df = false ∧ (g 29 = 0 → Host.refuses) ∧
    (g 29 ≠ 0 → GC rt S σ hc t m0 (LS σ [] [(g 29, 32 * t.slots.size)])
      ((g 29, 32 * t.slots.size) :: hc.blocks t.slots.size) d ∧ IndexAt d.dmem (aOf m0) hc t)

end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ σc σ' : RtState} {hc : IndexHdr} {t : Index}
  {m0 : MachineData}

/-- **Memory a callee keeps**: a byte data memory at the call, not the runtime's, not on the
callee's stack and not given to it. -/
theorem post_keeps {Gc Gr : BitVec 64 → Prop} {m1 m2 : MachineData} (hpost : RtPostRel rt S σc σ' Gc Gr m1 m2)
    {q : BitVec 64} (hm : (m1.dmem.get? q).isSome) (ho : ¬ σc.own q) (hs : ¬ scratch m1 S q)
    (hg : ¬ Gc q) : m2.dmem.get? q = m1.dmem.get? q :=
  hpost.2.2.2.1 q fun h ↦ by
    rcases h with h | h | h | h
    · exact ho h
    · exact hs h
    · exact hg h
    · exact not_isNone_of_isSome hm h

omit [Host] in
/-- The callee's stack, below the frame: part of the function's stack. -/
theorem callee_scratch {m1 : MachineData} (hr : rspOf m1 = rspOf m0 - BitVec.ofNat 64 insertFrame)
    (hs : S + insertFrame ≤ (rspOf m0).toNat) (htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    {q : BitVec 64} (h : scratch m1 S q) :
    InRange (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)) S q ∧
      scratchRet m0 (S + insertFrame) q := by
  have hIF : insertFrame = 80 := rfl
  have hrm : (rspOf m1).toNat = (rspOf m0).toNat - insertFrame := by
    rw [hr]; exact toNat_sub_of_le (by omega)
  have hst : (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)).toNat =
      (rspOf m0).toNat - (S + insertFrame) := toNat_sub_of_le hs
  rw [scratch_iff (by rw [hrm]; omega), hrm] at h
  refine ⟨?_, ?_⟩
  · rw [Runtime.inRange_iff (by rw [hst]; omega), hst]; omega
  · unfold scratchRet; rw [Runtime.inRange_iff (by rw [hst]; omega), hst]; omega

omit [Host] in
/-- The frame's first `80` bytes, region 0 of a cut at `rsp0 - 80`: the function's stack. -/
theorem frame_wr {env : Env} (h0 : env.regions[0]? = some (rspOf m0 - 80#64, 88))
    (hs : S + insertFrame ≤ (rspOf m0).toNat) {a : BitVec 64} (ha : InLim env lim0 a) :
    WrI S m0 a := by
  obtain ⟨pr, hpr, b, sz, hb, hlo, hhi⟩ := ha
  rw [show lim0 = [(0, 0, 80)] from rfl, List.mem_singleton] at hpr
  subst hpr
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hIF : insertFrame = 80 := rfl
  have htop := (rspOf m0).isLt
  have h80 : (rspOf m0 - 80#64).toNat = (rspOf m0).toNat - 80 := toNat_sub_of_le (by omega)
  have hst : (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)).toNat =
      (rspOf m0).toNat - (S + insertFrame) := toNat_sub_of_le hs
  dsimp only at hlo hhi
  rw [h80] at hlo hhi
  show InRange _ _ a
  rw [Runtime.inRange_iff (by rw [hst]; omega), hst]; omega

omit [Host] in
theorem shl5_eq {i : Nat} (h : 32 * i < 2 ^ 64) :
    BitVec.ofNat 64 i <<< (5 : Nat) = BitVec.ofNat 64 (32 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h]
  omega

end

public section

variable [Host] {C : RunCfg} {rt : Runtime} {S : Nat} {σ : RtState} {hc : IndexHdr} {t : Index}
  {m0 : MachineData} {k : Nat}

/-- **`malloc(32 n)`**: from the entry walk's call, the machine reaches `28` (`PM`). -/
theorem mal_edge (hC : C.OkW) (hac : InsIn C S m0) (hSb : C.rt.budget ≤ S) (hpre : BasePre C.rt S σ hc t m0)
    (hg : t.slots.size < 2 * (t.len + 1)) (h58 : t.slots.size < 2 ^ 58) {st1 : MachineState}
    (hm : Match (entryC.envAt k (g0 m0) m0) wE.S2 st1.data)
    (hpc : Stop.Ok (entryC.envAt k (g0 m0) m0) k st1 (.call "malloc" 28)) :
    Eventually C.tr (fun st2 ↦ ∃ g', AtI k S σ m0 (hc.blocks t.slots.size) mC (PM C.rt S σ hc t m0) g' st2) st1 := by
  have hA := entry_at (k := k) hpre
  obtain ⟨hrt, hdf, hidx, hwf, ⟨hbl, hmap, hdisj, hno, hga⟩, -, -⟩ := id hpre
  have G := geo_of hdisj hrt.1.1
  have hs : S + insertFrame ≤ (rspOf m0).toNat := hrt.1.1
  have hIF : insertFrame = 80 := rfl
  have GC0 : GC C.rt S σ hc t m0 (· = σ) (hc.blocks t.slots.size) m0 :=
    ⟨hpre, hg, hdf.df, ⟨σ, rfl, Frame.refl hrt, hbl, hno, hmap, HoleKept.refl _⟩, fun _ h ↦ .inr (.inr h), hdisj,
      fun i hi ↦ hidx.2.2.2.1 i hi⟩
  have hb1 : (entryC.envAt k (g0 m0) m0).base 1 = aOf m0 := g0_a
  obtain ⟨-, l16, -, -, -⟩ := idx_loads hb1 hidx
  have hr0 : (entryC.envAt k (g0 m0) m0).regions[0]? = some (rspOf m0 - 80#64, 88) := by
    rw [← g0_17]; rfl
  -- The walk's writes, in the frame.
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 : SameOutside m0.dmem st1.data.dmem (InLim (entryC.envAt k (g0 m0) m0) lim0) :=
    hm.sameOutside_within hA.wf wE_S2_writes
  have hrun1 := RtI.step hrt GC0.run hga GC0.src (fun p hp ↦ GC0.wrGI hp) hk1 hso1
    (fun q hq ↦ .inl (frame_wr hr0 hs hq)) (holeKept_of_match hA.wf rfl hm)
  obtain ⟨σ1, hσ1, hF1, hbl1, hno1, hma1, hhk1⟩ := hrun1
  rw [hσ1] at hF1 hbl1 hno1
  have hr1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 insertFrame := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ wE_S2_rsp]
    show (entryC.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hr0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hpre1 : RtPre C.rt S σ st1.data := RtPre.of_frame_down hrt hF1 hr1 (by omega)
    fun p hp hsr ↦ by
      have := GC0.stk_apart hsr
      rcases hp with hp | hp
      · exact this.1 hp
      · exact this.2 hp
  have hrdi : (reg st1.data .rdi).toNat = 32 * t.slots.size := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi _ wE_S2_rdi]
    show (BinOp.apply .shl .W64 ((entryC.envAt k (g0 m0) m0).load 1 16 8) (BitVec.ofNat 64 5)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, l16]
    rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl, shl5_eq (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- Bytes the walk's environment and the call keep: the frame, the `Index`, the GOT slots.
  have hfrB : ∀ i < 88, scratchRet m0 (S + insertFrame) (rspOf m0 - 80#64 + BitVec.ofNat 64 i) ∧
      ¬ InRange (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)) S
        (rspOf m0 - 80#64 + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨(frame_stack G (inRange_off0 hi)).1, (frame_stack G (inRange_off0 hi)).2.1⟩
  have hstkM : ∀ q, scratchRet m0 (S + insertFrame) q → (st1.data.dmem.get? q).isSome := fun q hq ↦
    hk1 _ (mapped_at hrt.1.2.2 hq)
  refine Eventually.monoR (At2.callR hA hm hpc (hC.malloc S hSb σ)
    ⟨⟨hpre1, by rw [hrdi]; have := two_le_size hwf; omega, (by call_rule hm.df.trans hdf.df)⟩,
      hac.stk.below hr1 (Nat.le_refl _) hs hrt.1.2.1⟩ rfl (σ := σM)
    (res := [(.rax, 29)]) (resM := []) (p := 5) (lim := lim0) (clim := []) (cp := [])
    (H' := HI S σ m0 (hc.blocks t.slots.size)) (P' := PM C.rt S σ hc t m0)
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data S a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    ok_wE_M fun st2 ⟨⟨σ', hal⟩, hdf2⟩ ↦ ?_) fun _ h ↦ ⟨_, h⟩
  rw [hrdi] at hal
  obtain ⟨hpost, hcase, hhk2⟩ := hal
  refine ⟨⟨hpost.2.2.2.1.mono fun a h ↦ .inr (.inl h), fun a h ↦ ?_, fun r b n hb i hi h ↦ ?_,
      KeptOff.map_rt hpost.1.2 fun a h ↦ h.elim (fun h ↦ ⟨.inl h, .inl (.inl h)⟩) False.elim, hpost.1.1⟩, (fun c hcp ↦ by cases hcp), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq),
    (fun q hq ↦ by cases hq), fun a h ↦ ?_, ?_⟩
  · -- The callee's footprint: the runtime's, the callees' stack, not data memory.
    rcases h with h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl (callee_scratch hr1 hs hrt.1.2.1 h).1))
    · exact h.elim
    · exact .inr (isNone_of_kept hk1 h)
  · -- The walk's regions are apart from the footprint.
    rcases entry_regions0 (k := k) (d := m0) hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, -, rfl, l, hl, rfl⟩
    · obtain ⟨h1, h2⟩ := hfrB i hi
      rcases h with h | h | h | h
      · exact GC0.stk_not_own hF1 h1 h
      · exact h2 (callee_scratch hr1 hs hrt.1.2.1 h).1
      · exact h
      · exact not_isNone_of_isSome (hstkM _ h1) h
    · have hq : InRange (aOf m0) indexBytes (aOf m0 + BitVec.ofNat 64 i) := inRange_off0 hi
      rcases h with h | h | h | h
      · exact hno1 _ ⟨_, List.mem_singleton_self _, hq⟩ h
      · exact (GC0.stk_apart (callee_scratch hr1 hs hrt.1.2.1 h).2).1 hq
      · exact h
      · exact not_isNone_of_isSome (hk1 _ (hmap i hi)) h
    · have hl' := syms_rt hl
      rcases h with h | h | h | h
      · exact (hF1.2.2.2.2.2.1.1 l hl').2.2 i hi h
      · exact hrt.2.2.2.2.2 l hl' i hi (callee_scratch hr1 hs hrt.1.2.1 h).2
      · exact h
      · exact not_isNone_of_isSome (hk1 _ ((hrt.2.2.2.2.1.1 l hl').1.1 i hi)) h
  · rcases h with h | h
    · exact .inl (covered_all (ex := exOf [(.rax, 29)] []) (gC_gok _ _ _ _ _) cov_M
        (by rwa [List.append_nil] at h))
    · exact .inr (.inl h)
  · -- `PM` after the call.
    have hg21 : NativeRustcX64.Sym.Cfg.gC σM [(.rax, 29)] [] (entryC.envAt k (g0 m0) m0) st2.data 21 =
        BitVec.ofNat 64 t.slots.size := l16
    have hg29 : NativeRustcX64.Sym.Cfg.gC σM [(.rax, 29)] [] (entryC.envAt k (g0 m0) m0) st2.data 29 =
        reg st2.data .rax := rfl
    refine ⟨hpre, hg21, h58, hdf2, fun h0 ↦ (hcase.resolve_right fun h ↦ h.1 h0).2.2, fun hne ↦ ?_⟩
    rw [hg29] at hne ⊢
    rcases hcase with ⟨h0, -⟩ | ⟨-, hhd, -, hlive⟩
    · exact absurd h0 hne
    obtain ⟨hbm, hbw, hbs⟩ := hhd
    -- The `Index` and the old blocks, as at the entry.
    have hagree : ∀ q, InRange (aOf m0) indexBytes q ∨ InRegions (hc.blocks t.slots.size) q →
        st2.data.dmem.get? q = m0.dmem.get? q := fun q hq ↦ by
      obtain ⟨σx, hx, hown, hmd⟩ := GC0.mine hq
      rw [hx] at hown
      have hns : ¬ scratchRet m0 (S + insertFrame) q := fun hsr ↦
        hq.elim (GC0.stk_apart hsr).1 (GC0.stk_apart hsr).2
      have hs1 : st1.data.dmem.get? q = m0.dmem.get? q :=
        hso1 q fun hl ↦ hns (scratch_ret (frame_wr hr0 hs hl))
      rw [post_keeps hpost (hk1 _ hmd) hown (fun hsc ↦ hns (callee_scratch hr1 hs hrt.1.2.1 hsc).2)
        id, hs1]
    have hmi : ∀ q, InRange (reg st2.data .rax) (32 * t.slots.size) q →
        reg st2.data .rax + BitVec.ofNat 64 (q - reg st2.data .rax).toNat = q := fun q _ ↦ by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
      exact BitVec.sub_add_cancel q _
    have hn2 := two_le_size hwf
    refine ⟨⟨hpre, hg, hdf2, ⟨σ', fun x ↦ ?_, Frame.after_call hF1 hr1 hs hpost (fun _ h ↦ h) fun p h ↦ h.elim,
        fun x hx ↦ ?_, fun q hq ho ↦ ?_, fun i hi ↦ hpost.1.2 _
          (fun h ↦ h.elim (hno1 _ ⟨_, List.mem_singleton_self _, inRange_off0 hi⟩) id) (hma1 i hi), hhk1.trans hhk2⟩, fun q ⟨x, hx, hq⟩ ↦ ?_, ?_,
        slots_of_agree GC0.oldS fun q hq ↦ hagree q (.inr ⟨_, List.mem_cons_self .., hq⟩)⟩,
      IndexAt.of_agree hidx hagree⟩
    · rw [hlive]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true]
      tauto
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨by rw [hlive]; exact List.mem_cons_self .., hbm, hbw⟩
      · exact ⟨by rw [hlive]; exact List.mem_cons_of_mem _ (hbl1 x hx).1,
          (hpost.2.2.1.2.2 x (by rw [hlive]; exact List.mem_cons_of_mem _ (hbl1 x hx).1)).1, (hbl1 x hx).2.2⟩
    · rcases hpost.2.2.2.2.1 q ho with h | h | h
      · exact hno1 q hq h
      · obtain ⟨r, hr, hq'⟩ := hq
        rw [List.mem_singleton] at hr
        subst hr
        exact not_isNone_of_isSome (hk1 _ (mapped_at hmap hq')) h
      · exact h
    · rcases List.mem_cons.mp hx with rfl | hx
      · have := (hbs _ hq).1
        rw [hmi q hq] at this
        rcases this with h | h | h
        · exact .inl h
        · exact .inr (.inl (isNone_of_kept hk1 h))
        · exact h.elim
      · exact .inr (.inr ⟨x, hx, hq⟩)
    · -- The block is apart from the stack, the `Index` and the old blocks.
      have hb : ∀ i < 32 * t.slots.size, σ.own (reg st2.data .rax + BitVec.ofNat 64 i) ∨
          (st1.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i)).isNone := fun i hi ↦ by
        rcases (hbs i hi).1 with h | h | h
        · exact .inl h
        · exact .inr h
        · exact h.elim
      have hnew : ∀ r ∈ stackRegion m0 (S + insertFrame) :: (aOf m0, indexBytes) ::
          hc.blocks t.slots.size, Apart (reg st2.data .rax) (32 * t.slots.size) r.1 r.2 := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · refine handed_apart (by omega) (by unfold stackRegion; omega) hb fun i hi ↦ ?_
          have hsr : scratchRet m0 (S + insertFrame)
              ((stackRegion m0 (S + insertFrame)).1 + BitVec.ofNat 64 i) := inRange_off0 hi
          exact ⟨hstkM _ hsr, hrt.2.2.2.1 _ hsr⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · refine handed_apart (by omega) (show 0 < 56 by decide) hb fun i hi ↦ ⟨hk1 _ (hmap i hi), ?_⟩
          exact hno _ ⟨_, List.mem_singleton_self _, inRange_off0 hi⟩
        · have hl := hbl r hr
          refine handed_apart (by omega) ?_ hb fun i hi ↦ ⟨hk1 _ (hl.2.1 i hi),
            hrt.2.2.1.1 r hl.1 i hi⟩
          simp only [IndexHdr.blocks, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> dsimp only <;> omega
      exact disjoint_perm (List.perm_middle (l₁ := [stackRegion m0 (S + insertFrame),
        (aOf m0, indexBytes)])).symm (disjoint_cons hdisj hbw hnew)

end

end ProverX64V3Clmul.Hints.Insert