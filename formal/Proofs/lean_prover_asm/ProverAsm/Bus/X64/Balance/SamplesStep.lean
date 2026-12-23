module

public import ProverAsm.Bus.X64.Balance.Samples
public import ProverAsm.Bus.X64.Balance.LayoutsStep
public import ProverAsm.Transcript.X64Tier.Draw

/-!
# `leaf::prove_balance`: the samples' steps (432 to 776)

The facts at the samples' cuts (`PSm j`, after `j` draws): what every such cut keeps (`PSb`): the layouts' (`LysAt`), the `ProverState` as at the entry
but its `FiatShamirState` (`PsKeptS`), `w`'s block (ghost 79) a live block handed out since the entry, apart from the
tuples' and the layouts' blocks (`WApart`), the sponge after `j` draws at the `FiatShamirState`, the challenges drawn
in ghosts `80 + 3 i` (`LimbsAt`), the round constants, and the facts `Q` of the ghosts below 78 that `check_bus_shape`
leaves.

A sample writes only the entry's stack, the `FiatShamirState` and `w`'s block (`SampW`), which none of these facts
but the sponge's reads (`psm_keep`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.LeafLayout ProverAsm.Bus.X64
open ProverAsm.Model.Bus.Balance
open ProverAsm.Statement.TranscriptTier (FsAt RcAt rcSize duplexStack duplexed DuplexSpec DuplexPre)
open ProverAsm.Transcript.X64Tier (LimbsAt sampledN_ground sampledN_duplex getD_sampledN_succ getD_sampledN_last
  sampled_none limbsAt_of)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance

local notation "rcAddr" => ProverAsm.Statement.TranscriptTier.rcAddr

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

/-- **The `ProverState` as at the entry but its `FiatShamirState`**: the entry's live blocks still live, its
regions' bytes past the `FiatShamirState`'s 240 the entry's. -/
def PsKeptS (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs) (σ : RtState) (d : MachineData) : Prop :=
  (∀ b ∈ σ0.live, b ∈ σ.live) ∧
    ∀ p, InRegions (psRegs m0 a) p → ¬InRange (psOf m0) 240 p → d.dmem.get? p = m0.dmem.get? p

theorem PsKept.s {σ0 : RtState} {m0 : MachineData} {a : BalanceArgs} {σ : RtState} {d : MachineData}
    (h : PsKept σ0 m0 a σ d) : PsKeptS σ0 m0 a σ d :=
  ⟨h.1, fun p hp _ => h.2 p hp⟩

/-- `w`'s block (ghost 79) apart from the tuples' and the layouts' blocks. -/
def WApart (a : BalanceArgs) (g : Nat → BitVec 64) : Prop :=
  Apart (g 33) 256 (g 79) 384 ∧
    ∀ l < 3, sideBs a l ≠ [] → Apart (g (43 + 4 * l)) (8 * (sideBs a l).length) (g 79) 384

/-- **What every sample's cut keeps**, the runtime at `σ`: the layouts', the `ProverState` but its sponge, `w`'s
block, `Q`, the round constants. -/
def PSb [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)
    (Q : (Nat → BitVec 64) → Prop) (n : Nat) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LysAt rt σ0 m0 a n 3 σ g d ∧ PsKeptS σ0 m0 a σ d ∧ (g 79, 384) ∈ σ.live ∧ NewBlk σ0 m0 σ d (g 79) 384 ∧
    WApart a g ∧ Q g ∧ RcAt d.dmem

/-- **After `j` draws**, the runtime at `σ`: `PSb`, the sponge after `j` draws, their challenges in ghosts
`80 + 3 i`. -/
def PSmAt [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)
    (Q : (Nat → BitVec 64) → Prop) (n j : Nat) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PSb rt σ0 m0 a Q n σ g d ∧ FsAt d.dmem (psOf m0) (sampledN a.ps.sponge j).2 ∧
    ∀ i < j, LimbsAt ((sampledN a.ps.sponge j).1.getD i 0) g (80 + 3 * i)

/-- **After `j` draws**: `PSmAt` at some `σ`. -/
def PSm [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)
    (Q : (Nat → BitVec 64) → Prop) (n j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σ, PSmAt rt σ0 m0 a Q n j σ g d

/-- The bytes a sample may write: the entry's stack, the `FiatShamirState`, `w`'s block. -/
def SampW (m0 : MachineData) (S : Nat) (g : Nat → BitVec 64) (p : BitVec 64) : Prop :=
  scratchRet m0 S p ∨ InRange (psOf m0) 240 p ∨ InRange (g 79) 384 p

/-! ## What a sample keeps -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

omit [Kraken.Labels] in
/-- The `FiatShamirState`'s bytes are the `ProverState`'s. -/
theorem ps240_in {p : BitVec 64} (hp : InRange (psOf m0) 240 p) : InRegions (psRegs m0 a) p :=
  ⟨_, List.mem_cons_self, ProverAsm.Transcript.X64Tier.InRange.mono hp (show 240 ≤ 288 by decide)⟩

/-- **A byte of a block handed out since the entry is no byte a sample writes** but `w`'s, when apart from it. -/
theorem newBlk_not_sampW (h : BalancePre rt S σ0 T pool wp cell sc a m0) {σ : RtState} {d : MachineData}
    {g : Nat → BitVec 64} {b : BitVec 64} {n : Nat} (hb : NewBlk σ0 m0 σ d b n) (hap : Apart b n (g 79) 384) (hnw79 : NoWrap (g 79) 384)
    {i : Nat}
    (hi : i < n) : ¬SampW m0 S g (b + BitVec.ofNat 64 i) := by
  have hnw := hb.2.1
  have hin : InRange b n (b + BitVec.ofNat 64 i) := ProverAsm.Transcript.X64Tier.inRange_add _ hi
  rintro (hr | hp | hw)
  · obtain ⟨hm, hn⟩ := ret_entry h hr
    rcases (hb.2.2 i hi).1 with ho | hu
    · exact hn ho
    · unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hm; cases hm
  · exact ps_not_new h hb (ps240_in hp) hin
  · exact not_inRange_of_apart hap hnw hnw79 hw hin

/-- The `ProverState`'s region: off the stack, none of the runtime's at the entry, apart from the GOT slots. -/
theorem ps_region (h : BalancePre rt S σ0 T pool wp cell sc a m0) :
    OffStack m0 S (psOf m0) 288 ∧ (∀ i < 288, ¬σ0.own (off (psOf m0) i)) ∧ GotApart (psOf m0) 288 :=
  (pre_regs h).1 _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- The round constants' region: off the stack, none of the runtime's at the entry, apart from the
`ProverState`'s. -/
theorem rc_region (h : BalancePre rt S σ0 T pool wp cell sc a m0) :
    OffStack m0 S rcAddr rcSize ∧ (∀ i < rcSize, ¬σ0.own (off rcAddr i)) ∧ Apart (psOf m0) 288 rcAddr rcSize := by
  have hr := pre_regsRc h
  obtain ⟨h1, h2, -⟩ := hr.1 _ (List.mem_append_right _ (List.mem_singleton_self _))
  exact ⟨h1, h2, (List.pairwise_append.mp hr.2).2.2 (psOf m0, 288) (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))) _ (List.mem_singleton_self _)⟩

/-- **What a sample keeps**: `PSb` across a change of memory in `SampW` that keeps data memory. -/
theorem psm_keep (h : BalancePre rt S σ0 T pool wp cell sc a m0) {Q : (Nat → BitVec 64) → Prop} {n : Nat}
    {σ : RtState} {g : Nat → BitVec 64} {d d' : MachineData} (hP : PSb rt σ0 m0 a Q n σ g d)
    (hs : SameOutside d.dmem d'.dmem (SampW m0 S g)) (hkd : Kept d.dmem d'.dmem) (hdf : d'.df = false) :
    PSb rt σ0 m0 a Q n σ g d' := by
  obtain ⟨hL, hk, hw, hnb, hap, hq, hrc⟩ := hP
  obtain ⟨-, hargs, h33, h16, h27, h40, htup, hrt, hlv, hnb33, hlays⟩ := hL
  have hnw79 := hnb.2.1
  have hbyte : ∀ {b : BitVec 64} {m : Nat}, NewBlk σ0 m0 σ d b m → Apart b m (g 79) 384 → ∀ i < m,
      d'.dmem.get? (b + BitVec.ofNat 64 i) = d.dmem.get? (b + BitVec.ofNat 64 i) :=
    fun hb hab i hi => hs _ (newBlk_not_sampW h hb hab hnw79 hi)
  have hw79 : ∀ {x : BitVec 64}, InRange (g 79) 384 x → (σ0.own x ∨ Unm m0 x) ∧ ¬σ.own x := fun hx => by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
    exact hnb.2.2 i hi
  refine ⟨⟨hdf, hargs, h33, h16, h27, h40, fun j hj => ?_, ?_, hlv, hnb33.kept hkd, fun l hl => ?_⟩,
    ⟨hk.1, fun p hp hn => ?_⟩, hw, hnb.kept hkd, hap, hq, fun i hi => ?_⟩
  · obtain ⟨t1, t2⟩ := htup j hj
    refine ⟨UsizeAt.of_eq t1 fun i hi => ?_, UsizeAt.of_eq t2 fun i hi => ?_⟩ <;>
      (rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hbyte hnb33 hap.1 _ (by omega))
  · refine hrt.frame hs hkd (fun x hx => ?_) fun l hl i hi hx => ?_
    · rcases hx with hr | hp | hx
      · obtain ⟨hm, hn⟩ := ret_entry h hr
        exact entry_not_own hrt hm hn
      · exact ps_not_own h hrt (ps240_in hp)
      · exact (hw79 hx).2
    · rcases hx with hr | hp | hx
      · exact (pre_rt h).2.2.2.2.2 l hl i hi hr
      · exact (ps_region h).2.2 l hl i hi (ProverAsm.Transcript.X64Tier.InRange.mono hp (by decide))
      · exact hrt.2.1.2.2.1 _ hw l hl i hi hx
  · obtain ⟨l0, l2, l3, lu, lb⟩ := hlays l hl
    refine ⟨l0, l2, l3, LayoutOf.StackOffsets.UsizesAt.of_eq lu fun i hi => ?_,
      lb.imp id fun hb => ⟨hb.1, hb.2.kept hkd⟩⟩
    rw [offsets_len] at hi
    rcases lb with he | ⟨-, hb⟩
    · rw [he] at hi; exact absurd hi (Nat.not_lt_zero _)
    · exact hbyte hb (hap.2 l hl fun he => by rw [he] at hi; exact absurd hi (Nat.not_lt_zero _)) i hi
  · refine (hs p fun hx => ?_).trans (hk.2 p hp hn)
    rcases hx with hr | hq | hx
    · exact (ps_facts h hp).2.1 hr
    · exact hn hq
    · exact ps_not_new h hnb hp hx
  · have hl : ProverAsm.Statement.Keccak.rcBytes.length = rcSize := rfl
    have hi' : i < rcSize := hl ▸ hi
    obtain ⟨hoff, hown, hap'⟩ := rc_region h
    have hin : InRange rcAddr rcSize (rcAddr + BitVec.ofNat 64 i) := ProverAsm.Transcript.X64Tier.inRange_add _ hi'
    refine (hs _ fun hx => ?_).trans (hrc i hi)
    rcases hx with hr | hq | hx
    · exact offStack_not_ret h hoff hi' hr
    · exact not_inRange_of_apart hap' (ps_region h).1.1 hoff.1 hin
        (ProverAsm.Transcript.X64Tier.InRange.mono hq (show 240 ≤ 288 by decide))
    · have hm : (m0.dmem.get? (rcAddr + BitVec.ofNat 64 i)).isSome := by
        rw [(pre_ps h).2.2 i hi]; rfl
      rcases (hw79 hx).1 with ho | hu
      · exact hown i hi' ho
      · unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hm; cases hm

omit [Kraken.Labels] in
theorem LayAt.congr {σ : RtState} {d : MachineData} {g g' : Nat → BitVec 64} {l : Nat} (hl : l < 3)
    (he : ∀ i < 78, g' i = g i) (h : LayAt σ0 m0 a σ d g l) : LayAt σ0 m0 a σ d g' l := by
  unfold LayAt at h ⊢
  rw [he (42 + 4 * l) (by omega), he (44 + 4 * l) (by omega), he (45 + 4 * l) (by omega),
    he (43 + 4 * l) (by omega)]
  exact h

/-- **`LysAt` with other ghosts from 78 on.** -/
theorem LysAt.congr {n l : Nat} (hl : l ≤ 3) {σ : RtState} {d : MachineData} {g g' : Nat → BitVec 64}
    (he : ∀ i < 78, g' i = g i) (h : LysAt rt σ0 m0 a n l σ g d) : LysAt rt σ0 m0 a n l σ g' d := by
  obtain ⟨hdf, hargs, h33, h16, h27, h40, htup, hrt, hlv, hnb, hlays⟩ := h
  exact ⟨hdf, fun k hk => (he _ (by omega)).trans (hargs k hk), by rw [he 33 (by omega)]; exact h33,
    by rw [he 33 (by omega)]; exact h16, by rw [he 27 (by omega)]; exact h27, by rw [he 40 (by omega)]; exact h40,
    by rw [he 33 (by omega), he 26 (by omega)]; exact htup, hrt, by rw [he 33 (by omega)]; exact hlv,
    by rw [he 33 (by omega)]; exact hnb, fun j hj => (hlays j hj).congr (by omega) he⟩

omit [Kraken.Labels] in
/-- **`WApart` with other ghosts from 80 on.** -/
theorem WApart.congr {g g' : Nat → BitVec 64} (he : ∀ i < 80, g' i = g i) (h : WApart a g) : WApart a g' := by
  have e79 := he 79 (by omega)
  exact ⟨by rw [he 33 (by omega), e79]; exact h.1, fun l hl hne => by
    rw [he (43 + 4 * l) (by omega), e79]; exact h.2 l hl hne⟩

/-- **`PSb` with other ghosts from 80 on**, `Q` blind to those from 78. -/
theorem PSb.congr {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g')
    {n : Nat} {σ : RtState} {d : MachineData} {g g' : Nat → BitVec 64} (he : ∀ i < 80, g' i = g i)
    (h : PSb rt σ0 m0 a Q n σ g d) : PSb rt σ0 m0 a Q n σ g' d := by
  have e : ∀ i < 78, g' i = g i := fun i hi => he i (by omega)
  obtain ⟨hL, hk, hw, hnbw, hap, hq, hrc⟩ := h
  have e79 := he 79 (by omega)
  exact ⟨hL.congr (le_refl _) e, hk, by rw [e79]; exact hw, by rw [e79]; exact hnbw, hap.congr he, hQ g g' e hq, hrc⟩

/-! ## The ghosts after a sample's call -/

omit [Kraken.Labels] in
theorem resD_eq (o j : Nat) :
    resD o j = [(0, o + 8 * 0, 80 + 3 * j + 0), (0, o + 8 * 1, 80 + 3 * j + 1), (0, o + 8 * 2, 80 + 3 * j + 2)] :=
  rfl

theorem gC_resD_lt (env : Env) (d : MachineData) {o j i : Nat} (hi : i < 80 + 3 * j) :
    gC [] [] (resD o j) env d i = env.vars i := by
  have hf : (resD o j).find? (fun q => q.2.2 == i) = none := by
    refine List.find?_eq_none.mpr fun x hx => ?_
    simp only [resD, List.mem_map, List.mem_range] at hx
    obtain ⟨t, -, rfl⟩ := hx
    simp only [beq_iff_eq]
    omega
  unfold gC
  rw [hf]
  rfl

theorem gC_resD_t (env : Env) (d : MachineData) {o j t : Nat} (ht : t < 3) :
    gC [] [] (resD o j) env d (80 + 3 * j + t) = word d.dmem (env.base 0 + BitVec.ofNat 64 (o + 8 * t)) := by
  have hf : (resD o j).find? (fun q => q.2.2 == 80 + 3 * j + t) = some (0, o + 8 * t, 80 + 3 * j + t) := by
    rw [resD_eq]
    interval_cases t <;> simp
  unfold gC
  rw [show ([] : List (Reg64 × Nat)).find? (fun q => q.2 == 80 + 3 * j + t) = none from rfl]
  simp only
  rw [hf]

/-! ## A sample's call of `duplex` -/

end

end

end ProverAsm.Bus.X64.Balance
