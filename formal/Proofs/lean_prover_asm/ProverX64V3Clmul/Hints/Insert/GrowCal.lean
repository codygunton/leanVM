module

public import ProverX64V3Clmul.Hints.Insert.GrowCall
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.AllocStop
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Index::insert`'s growth: the last slots and `calloc` (x86-64)

The remainder loop's last step (`w14.S1`) zeroes the last two slots, writes the slots' header
(`2 n`, the new block, `2 n`) and calls `calloc(2 n, 1)` for the tags.

- `lim_win`: a growth walk's write, in the frame's first `80` bytes, the `Index` or the window.
- `cal_walk`: the facts after the walk.
-/

namespace ProverX64V3Clmul.Hints.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Hints
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.KeccakGkr LeanVM.Parameters
open ProverX64V3Clmul.Execute.IndexInsert

set_option Elab.async false

public section

variable [Host] {C : RunCfg} {rt : Runtime} {S : Nat} {σ : RtState} {hc : IndexHdr} {t : Index}
  {m0 : MachineData} {k : Nat}

/-- **A growth walk's write**, as numbers: in the frame's first `80` bytes, the `Index` or the
window (region `5`, its first `w` bytes). -/
theorem lim_win {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hrs : c.rs.take 5 = base5)
    (hB : B5 m0 g) {w : Nat} {lim : List (Nat × Nat × Nat)} (hl : limOk w lim = true)
    {q : BitVec 64} (hq : InLim (c.envAt k g d) lim q) :
    ((rspOf m0 - 80#64).toNat ≤ q.toNat ∧ q.toNat < (rspOf m0 - 80#64).toNat + 80) ∨
      ((aOf m0).toNat ≤ q.toNat ∧ ∃ pr ∈ lim, pr.1 = 1 ∧ q.toNat < (aOf m0).toNat + pr.2.2) ∨
      ∃ b n, (c.envAt k g d).regions[5]? = some (b, n) ∧ b.toNat ≤ q.toNat ∧
        q.toNat < b.toNat + w := by
  obtain ⟨pr, hpr, b, sz, hb, hlo, hhi⟩ := hq
  have hpc := List.all_eq_true.mp hl pr hpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
  rcases hpc with (⟨h0, hh⟩ | ⟨h0, hh⟩) | ⟨h0, hh⟩
  · rw [h0] at hb
    rcases base5_regions hrs hB (by decide) hb with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl ⟨by omega, by omega⟩
    · omega
    · omega
  · rw [h0] at hb
    rcases base5_regions hrs hB (by decide) hb with ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩
    · omega
    · exact .inr (.inl ⟨by omega, pr, hpr, h0, by omega⟩)
    · omega
  · rw [h0] at hb
    exact .inr (.inr ⟨b, sz, hb, by omega, by omega⟩)

/-- **After the remainder loop's last step**: the new block tracked and all zero, the slots' header
new, the tags' header old. -/
theorem cal_walk {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : AtI k S σ m0 (hc.blocks t.slots.size) l14C (P14 rt S σ hc t m0) g st)
    (h1 : (g 40).toNat = 1) (hm : Match (l14C.envAt k g st.data) w14.S1 st1.data) :
    GC rt S σ hc t m0 (LS σ [] [nblk g t]) (nblk g t :: hc.blocks t.slots.size) st1.data ∧
      (∀ i < 2 * t.slots.size, SlotAt st1.data.dmem (g 29 + BitVec.ofNat 64 (16 * i)) (0, 0)) ∧
      VecHdrAt st1.data.dmem (aOf m0) ⟨BitVec.ofNat 64 (2 * t.slots.size), g 29⟩
        (2 * t.slots.size) ∧
      VecHdrAt st1.data.dmem (aOf m0 + 24#64) ⟨BitVec.ofNat 64 t.slots.size, hc.tags⟩
        t.slots.size := by
  obtain ⟨j, z, h31, -, heq⟩ := hA.p
  have hB := base5_ghosts hA rfl rfl
  have G := z.gc.geo
  have hN := two_le_size z.gc.pre.2.2.2.1
  have hj : j = 2 * t.slots.size - 2 := by omega
  obtain ⟨hnw, hiA, hoA⟩ := nblk_apart z.gc
  have hIB : indexBytes = 56 := rfl
  unfold Apart at hiA
  have hb5 : (l14C.envAt k g st.data).regions[5]? =
      some (g 29 + BitVec.ofNat 64 (16 * j), 32) := by rw [← h31]; rfl
  have hb1 : (l14C.envAt k g st.data).regions[1]? = some (aOf m0, 56) := by
    rw [← hB.a]; rfl
  have hv : (l14C.envAt k g st.data).vars 21 = BitVec.ofNat 64 t.slots.size := z.n
  have hso := hm.sameOutside_within hA.wf w14_S1_writes
  have hlim : ∀ q, InLim (l14C.envAt k g st.data) limCal q →
      ((rspOf m0 - 80#64).toNat ≤ q.toNat ∧ q.toNat < (rspOf m0 - 80#64).toNat + 80) ∨
        ((aOf m0).toNat ≤ q.toNat ∧ q.toNat < (aOf m0).toNat + 24) ∨
        ((g 29).toNat + 16 * j ≤ q.toNat ∧ q.toNat < (g 29).toNat + 16 * j + 32) := fun q hq ↦ by
    rcases lim_win (w := 32) rfl hB (by decide) hq with h | h | ⟨b, n, hb, h2, h3⟩
    · exact .inl h
    · obtain ⟨h0, pr, hpr, h1, h2⟩ := h
      have : pr.2.2 = 24 := by
        simp only [limCal, List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl | rfl <;> simp_all
      exact .inr (.inl ⟨h0, by omega⟩)
    · rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [toNat_off (by omega)] at h2 h3
      exact .inr (.inr ⟨h2, h3⟩)
  -- The frame is apart from the new block and the `Index`'s last `32` bytes.
  have hIF : insertFrame = 80 := rfl
  have hs := z.gc.pre.1.1.1
  have h80 : (rspOf m0 - 80#64).toNat = (rspOf m0).toNat - 80 := toNat_sub_of_le (by omega)
  have hst : (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)).toNat =
      (rspOf m0).toNat - (S + insertFrame) := toNat_sub_of_le hs
  have hsN : Apart (stackRegion m0 (S + insertFrame)).1 (stackRegion m0 (S + insertFrame)).2
      (g 29) (32 * t.slots.size) :=
    (List.pairwise_cons.mp z.gc.apart.2).1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  unfold Apart stackRegion at hsN
  rw [hst] at hsN
  have := G.r8; have := G.a; have := G.a_st
  refine ⟨GC.walk hA z.gc rfl hB (w := 32) (fun b n hb q hq ↦ ?_) hm w14_S1_writes (by decide),
    fun i hi ↦ ?_, ?_, ?_⟩
  · rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨inRegions_of_win (List.mem_cons_self ..) hnw (by omega) hq, fun hq' ↦ ?_⟩
    rw [Runtime.inRange_iff (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)] at hq
    rw [Runtime.inRange_iff (by have := G.sl; omega)] at hq'
    have hsl := hoA _ (List.mem_cons_self ..)
    unfold Apart at hsl
    dsimp only at hsl
    omega
  · by_cases hij : i < j
    · refine SlotAt.of_agree (z.zero i hij) fun jj hjj ↦ hso _ fun hx ↦ ?_
      have hq : (g 29 + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 jj).toNat =
          (g 29).toNat + 16 * i + jj := by
        rw [toNat_off (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)]
      rcases hlim _ hx with h | h | h <;> rw [hq] at h <;> omega
    · obtain ⟨hk8, hx4⟩ := zw_spec w14_S1_zero (s := i - j) (by omega)
      have := zslot hm hb5 (by omega) hk8 hx4
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * j + 16 * (i - j) = 16 * i by omega]
        at this
  · obtain ⟨w0, w8, w16⟩ := w14_S1_hdr
    have e2 : ((n2S.eval (l14C.envAt k g st.data)).toNat % 256 ^ 8) = 2 * t.slots.size := by
      rw [ev_n2 hv, BitVec.toNat_ofNat]; omega
    have e29 : ((Sym.var 29).eval (l14C.envAt k g st.data)).toNat % 256 ^ 8 = (g 29).toNat := by
      show (g 29).toNat % 256 ^ 8 = _
      exact Nat.mod_eq_of_lt (g 29).isLt
    have a0 := wordAt_of_bytes (hm.bytesAt_write hb1 (o := 0) (n := 8) (by decide) w0)
    have a8 := wordAt_of_bytes (hm.bytesAt_write hb1 (o := 8) (n := 8) (by decide) w8)
    have a16 := wordAt_of_bytes (hm.bytesAt_write hb1 (o := 16) (n := 8) (by decide) w16)
    rw [e2, show aOf m0 + BitVec.ofNat 64 0 = aOf m0 from BitVec.add_zero _] at a0
    rw [e29] at a8
    rw [e2] at a16
    refine ⟨?_, a8, a16, ?_⟩
    · show WordAt _ _ 8 (BitVec.ofNat 64 (2 * t.slots.size)).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact a0
    · show 2 * t.slots.size ≤ (BitVec.ofNat 64 (2 * t.slots.size)).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨a0, a8, a16, hle⟩ := z.idx.2.1
    have hag : ∀ o, o < 24 → ∀ i, i < 8 → o + i < 32 →
        st1.data.dmem.get? (aOf m0 + 24#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
          st.data.dmem.get? (aOf m0 + 24#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      fun o ho i hi hoi ↦ hso _ fun hx ↦ by
        have hq : (aOf m0 + 24#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat =
            (aOf m0).toNat + 24 + o + i := by
          have := (aOf m0).isLt
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rcases hlim _ hx with h | h | h <;> rw [hq] at h <;> omega
    refine ⟨a0.of_agree fun i hi ↦ ?_, a8.of_agree fun i hi ↦ ?_, a16.of_agree fun i hi ↦ ?_, hle⟩
    · have := hag 0 (by decide) i hi (by omega)
      rwa [show aOf m0 + 24#64 + BitVec.ofNat 64 0 = aOf m0 + 24#64 from BitVec.add_zero _] at this
    · exact hag 8 (by decide) i hi (by omega)
    · exact hag 16 (by decide) i hi (by omega)

end

@[expose] public section

/-- The tags' new block (ghost `33`), `2 n` bytes. -/
abbrev tblk (g : Nat → BitVec 64) (t : Index) : Region := (g 33, 2 * t.slots.size)

/-- After `calloc` with a block: both new blocks tracked, the slots zero, the tags zero, the slots'
header new, the tags' header old. -/
structure CI [Host] (rt : Runtime) (S : Nat) (σ : RtState) (hc : IndexHdr) (t : Index)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  gc : GC rt S σ hc t m0 (LS σ [] [nblk g t, tblk g t])
    (tblk g t :: nblk g t :: hc.blocks t.slots.size) d
  zero : ∀ i < 2 * t.slots.size, SlotAt d.dmem (g 29 + BitVec.ofNat 64 (16 * i)) (0, 0)
  tags : BytesAt d.dmem (g 33) (List.replicate (2 * t.slots.size) 0)
  hdr : VecHdrAt d.dmem (aOf m0) ⟨BitVec.ofNat 64 (2 * t.slots.size), g 29⟩ (2 * t.slots.size)
  otags : VecHdrAt d.dmem (aOf m0 + 24#64) ⟨BitVec.ofNat 64 t.slots.size, hc.tags⟩ t.slots.size

/-- At `78`, after `calloc(2 n, 1)`: the tags' block in ghost `33` (null only if the host refuses), the old slots in
ghost `34`, their capacity in ghost `37`. -/
def PC [Host] (rt : Runtime) (S : Nat) (σ : RtState) (hc : IndexHdr) (t : Index)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BasePre rt S σ hc t m0 ∧ g 21 = BitVec.ofNat 64 t.slots.size ∧ t.slots.size < 2 ^ 58 ∧ d.df = false ∧ g 34 = hc.slots ∧
    g 37 = BitVec.ofNat 64 t.slots.size ∧ g 29 ≠ 0 ∧ (g 33 = 0 → Host.refuses) ∧ (g 33 ≠ 0 → CI rt S σ hc t m0 g d)

end

public section

variable [Host] {C : RunCfg} {rt : Runtime} {S : Nat} {σ : RtState} {hc : IndexHdr} {t : Index}
  {m0 : MachineData} {k : Nat}

/-- **`calloc(2 n, 1)`**: from the remainder loop's last step, the machine reaches `78` (`PC`). -/
theorem cal_edge (hC : C.OkW) (hac : InsIn C S m0) (hSb : C.rt.budget ≤ S) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : AtI k S σ m0 (hc.blocks t.slots.size) l14C (P14 C.rt S σ hc t m0) g st)
    (h1 : (g 40).toNat = 1) (hm : Match (l14C.envAt k g st.data) w14.S1 st1.data)
    (hpc : Stop.Ok (l14C.envAt k g st.data) k st1 (.call "calloc" 78)) :
    Eventually C.tr (fun st2 ↦ ∃ g', AtI k S σ m0 (hc.blocks t.slots.size) cC
      (PC C.rt S σ hc t m0) g' st2) st1 := by
  obtain ⟨gc1, hz1, hdr1, hot1⟩ := cal_walk hA h1 hm
  obtain ⟨σc, ha⟩ := gc1.at
  obtain ⟨j, z, h31, -, heq⟩ := hA.p
  have hB := base5_ghosts hA rfl rfl
  have hN := two_le_size z.gc.pre.2.2.2.1
  have h58 := z.n58
  obtain ⟨hnw, -, -⟩ := nblk_apart z.gc
  have hb5 : (l14C.envAt k g st.data).regions[5]? =
      some (g 29 + BitVec.ofNat 64 (16 * j), 32) := by rw [← h31]; rfl
  have hr0 : (l14C.envAt k g st.data).regions[0]? = some (rspOf m0 - 80#64, 88) := by
    rw [← hB.f]; rfl
  have hb1 : (l14C.envAt k g st.data).base 1 = aOf m0 := by
    rw [← hB.a]; rfl
  have hv : (l14C.envAt k g st.data).vars 21 = BitVec.ofNat 64 t.slots.size := z.n
  have hr1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 insertFrame := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ w14_S1_rsp]
    show (l14C.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hr0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi : (reg st1.data .rdi).toNat = 2 * t.slots.size := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi _ w14_S1_args.1, ev_n2 hv, BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  have hrsi : (reg st1.data .rsi).toNat = 1 := by
    show (st1.data.regs.get64 .rsi).toNat = _
    rw [hm.regs .rsi _ w14_S1_args.2]
    rfl
  have hpre1 := gc_pre gc1 ha hr1
  have h5 : ∀ b n, (l14C.envAt k g st.data).regions[5]? = some (b, n) → ∀ i < n,
      InRegions (nblk g t :: hc.blocks t.slots.size) (b + BitVec.ofNat 64 i) := fun b n hb i hi ↦ by
    rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact inRegions_of_win (List.mem_cons_self ..) hnw (o := 16 * j) (w := 32) (by omega)
      (inRange_off0 hi)
  obtain ⟨-, l16, -, -, -⟩ := idx_loads hb1 z.idx
  have l8 := (idx_loads hb1 z.idx).1
  have l0 : (l14C.envAt k g st.data).load 1 0 8 = BitVec.ofNat 64 t.slots.size := by
    have h := z.idx.1.1
    rw [← hb1, show (l14C.envAt k g st.data).base 1 =
      (l14C.envAt k g st.data).base 1 + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm] at h
    rw [load_of_wordAt h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine Eventually.monoR (At2.callR hA hm hpc (hC.calloc S hSb σc)
    ⟨⟨hpre1, by rw [hrdi, hrsi]; omega, (by call_rule hm.df.trans z.gc.df)⟩,
      hac.stk.below hr1 (Nat.le_refl _) z.gc.pre.1.1.1 z.gc.pre.1.1.2.1⟩ rfl (σ := σC)
    (res := [(.rax, 33)]) (resM := []) (p := 5) (lim := limCal) (clim := []) (cp := [])
    (H' := HG S σ m0 hc t) (P' := PC C.rt S σ hc t m0)
    (Rc := fun a ↦ σc.own a ∨ scratch st1.data S a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    ok_w14_C fun st2 ⟨hcp, hdf2⟩ ↦ ?_) fun _ h ↦ ⟨_, h⟩
  obtain ⟨σ', hal, hzr⟩ := hcp
  rw [hrdi, hrsi, Nat.mul_one] at hal hzr
  obtain ⟨hpost, hcase, hhkC⟩ := hal
  refine ⟨gc_eff rfl (by decide) hB h5 gc1 ha hr1 hpost (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun _ _ _ _ _ _ h ↦ h),
    (fun c hcp ↦ by cases hcp), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq),
    (fun q hq ↦ by cases hq), fun a h ↦ ?_, ?_⟩
  · rcases h with ⟨pr, hpr, hrest⟩ | h
    · have e : l14C.dirty ++ limCal ++ [] = (dirty2 ++ [(0, 0, 80), (1, 0, 24)]) ++ [(5, 0, 32)] :=
        rfl
      rw [e, List.mem_append, List.mem_singleton] at hpr
      rcases hpr with hpr | rfl
      · exact .inl (covered_all (ex := exOf [(.rax, 33)] []) (gC_gok _ _ _ _ _) cov_14C
          ⟨pr, hpr, hrest⟩)
      · exact .inr (.inl (win_hg z.gc (List.mem_cons_self ..) (o := 16 * j) (w := 32) (by omega)
          hb5 (lim := [(5, 0, 32)]) (by decide) (by decide) ⟨_, List.mem_singleton_self _, hrest⟩))
    · exact .inr (.inl h)
  · -- `PC` after the call.
    refine ⟨z.gc.pre, z.n, h58, hdf2, l8, l0, z.blk, fun h0 ↦ ProverAsm.Runtime.cause_of_null hcase h0, fun hne ↦ ?_⟩
    have hg33 : NativeRustcX64.Sym.Cfg.gC σC [(.rax, 33)] [] (l14C.envAt k g st.data) st2.data 33 =
        reg st2.data .rax := rfl
    rw [hg33] at hne
    rcases hcase with ⟨h0, -⟩ | ⟨-, hhd, -, hlive⟩
    · exact absurd h0 hne
    obtain ⟨hbm, hbw, hbs⟩ := hhd
    have hmi : ∀ q, InRange (reg st2.data .rax) (2 * t.slots.size) q →
        reg st2.data .rax + BitVec.ofNat 64 (q - reg st2.data .rax).toNat = q := fun q _ ↦ by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
      exact BitVec.sub_add_cancel q _
    have hb : ∀ i < 2 * t.slots.size, σc.own (reg st2.data .rax + BitVec.ofNat 64 i) ∨
        (st1.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i)).isNone := fun i hi ↦ by
      rcases (hbs i hi).1 with h | h | h
      · exact .inl h
      · exact .inr h
      · exact h.elim
    have hkeep : ∀ q, InRange (aOf m0) indexBytes q ∨
        InRegions (nblk g t :: hc.blocks t.slots.size) q → st2.data.dmem.get? q = st1.data.dmem.get? q :=
      fun q hq ↦ gc_keep gc1 ha hr1 hpost hq id
    have hIB : indexBytes = 56 := rfl
    have G := z.gc.geo
    refine ⟨gc_after (hh := hhkC) gc1 ha hr1 hpost (fun _ h ↦ h) hdf2 (fun _ h ↦ h.elim) (fun x ↦ ?_) ?_
        (gc_no_after ha hpost fun _ _ h ↦ h) (gc_map_after ha hpost fun _ _ h ↦ h) (fun q hq ↦ ?_) ?_
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (fun _ _ h ↦ h),
      fun i hi ↦ SlotAt.of_agree (hz1 i hi) fun jj hjj ↦ hkeep _ (.inr ⟨_, List.mem_cons_self ..,
        (inRange_off (n := 32 * t.slots.size) (by omega) : InRange (g 29) (32 * t.slots.size) _)⟩),
      (hzr hne).2, ?_, ?_⟩
    · -- The live blocks: the tags' new block and the others.
      rw [hlive, List.mem_cons, ha.q x]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true]
      tauto
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨by rw [hlive]; exact List.mem_cons_self .., hbm, hbw⟩
      · exact ⟨by rw [hlive]; exact List.mem_cons_of_mem _ (ha.live x hx).1,
          (hpost.2.2.1.2.2 x (by rw [hlive]; exact List.mem_cons_of_mem _ (ha.live x hx).1)).1, (ha.live x hx).2.2⟩
    · obtain ⟨x, hx, hq⟩ := hq
      rcases List.mem_cons.mp hx with rfl | hx
      · change InRange (reg st2.data .rax) (2 * t.slots.size) q at hq
        have := (hbs _ hq).1
        rw [hmi q hq] at this
        rcases this with h | h | h
        · rcases ha.f.2.2.2.2.1 q h with h' | h' | h' | h'
          · exact .inl h'
          · exact .inr (.inl h')
          · exact absurd h (ha.no q ⟨_, List.mem_singleton_self _, h'⟩)
          · exact .inr (.inr h')
        · exact ha.none_src h
        · exact h.elim
      · exact gc1.src q ⟨x, hx, hq⟩
    · refine gc_handed gc1 ha (by omega) hbw (fun r hr ↦ ?_) hb
      simp only [IndexHdr.blocks, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega
    · obtain ⟨a0, a8, a16, hle⟩ := hdr1
      refine ⟨a0.of_agree fun i hi ↦ hkeep _ (.inl (inRange_off0 (by omega))),
        a8.of_agree fun i hi ↦ hkeep _ (.inl (inRange_off (by omega))),
        a16.of_agree fun i hi ↦ hkeep _ (.inl (inRange_off (by omega))), hle⟩
    · obtain ⟨a0, a8, a16, hle⟩ := hot1
      refine ⟨a0.of_agree fun i hi ↦ hkeep _ (.inl ?_),
        a8.of_agree fun i hi ↦ hkeep _ (.inl ?_), a16.of_agree fun i hi ↦ hkeep _ (.inl ?_), hle⟩
      · exact inRange_off (by omega)
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_off (by omega)
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_off (by omega)

end

end ProverX64V3Clmul.Hints.Insert
