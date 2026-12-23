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

/-- The challenge's slot at `o` of region 0. -/
abbrev outA (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o

/-- A 16-aligned frame slot meets `alignFactAt`. -/
theorem alignAt_ok {env : Env} {o : Nat} (h : (env.base 0 + BitVec.ofInt 64 (o : Int)).toNat % 16 = 0) :
    ((alignFactAt 0 o 16).1.eval env).toNat < (alignFactAt 0 o 16).2 := by
  simp only [alignFactAt, Sym.eval, BinOp.apply]
  generalize env.base 0 + BitVec.ofInt 64 (o : Int) = x at h ⊢
  simp [ext, low, Width.bits]
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The frame's aligned slots meet `alignS`, RSP 8 above a multiple of 16 at the entry. -/
theorem alignS_ok {env : Env} (hb : env.base 0 = rspOf m0 - BitVec.ofNat 64 fsz) (h8 : (rspOf m0).toNat % 16 = 8)
    (hR : fsz ≤ (rspOf m0).toNat) : ∀ q ∈ alignS, (q.1.eval env).toNat < q.2 := by
  have hfz : fsz = 2464 := rfl
  have hlt := (rspOf m0).isLt
  have key : ∀ o : Nat, o < 2000 → o % 16 = 8 → (env.base 0 + BitVec.ofInt 64 (o : Int)).toNat % 16 = 0 := fun o ho h16 => by
    rw [hb, BitVec.ofInt_natCast, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega),
      toNat_sub_ofNat (by omega)]
    omega
  intro q hq
  simp only [alignS, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact alignAt_ok (key 280 (by decide) (by decide))
  · exact alignAt_ok (key 1224 (by decide) (by decide))

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- The regions of the samples' cuts after `malloc`: the frame's, the `FiatShamirState`, `w`'s block. -/
abbrev rsW : List (Nat × Nat) := rsS ++ [(79, 384)]

/-- The `FiatShamirState`'s ghost (30, the eighth stack argument) is the `ProverState`'s address. -/
theorem g30_eq (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} (hargs : ArgsG g m0) :
    g 30 = psOf m0 := by
  have e := hargs 7 (by decide)
  have ht := arg_toNat (pre_frame h).2.2.2.2.1 (k := 7) (by decide)
  apply BitVec.eq_of_toNat_eq
  show (g (23 + 7)).toNat = _
  rw [e, ht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← ht]; exact BitVec.isLt _)]

/-- **A write of a sample's walk**: to the frame below the return address, the ground's tag, or `w`'s block. -/
theorem lim_cases (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A : Cut2}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st)
    {rest : List (Nat × Nat)} (hrs : A.rs = rsS ++ rest) (h8 : ∀ x, rest[0]? = some x → x = (79, 384))
    (h30 : g 30 = psOf m0) (hnw : NoWrap (g 79) 384) {lim : List (Nat × Nat × Nat)}
    (hlim : ∀ q ∈ lim, q = (0, 0, fsz) ∨ q = (7, 0, 8) ∨ (q.1 = 8 ∧ q.2.2 ≤ 384)) {d : MachineData}
    {p : BitVec 64} (hp : InLim (A.envAt k g d) lim p) :
    scratchRet m0 S p ∨ InRange (psOf m0) 8 p ∨ InRange (g 79) 384 p := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hrs, List.getElem?_append_left (by decide)]; rfl
  rcases hlim q hq with rfl | rfl | ⟨hq8, hle⟩
  · exact .inl (frame_lim h hS hA h0 ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩).1
  · have e : (A.envAt k g d).regions[7]? = some (psOf m0, 240) := by
      show (A.regions g)[7]? = _
      rw [Cut.regions_get, hrs, List.getElem?_append_left (by decide), ← h30]
      rfl
    rw [e, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnw' := (ps_region h).1.1
    unfold NoWrap at hnw'
    simp only at h1 h2
    exact .inr (.inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩))
  · have hb' : (A.regions g)[8]? = some (b, sz) := by rw [← hq8]; exact hb
    rw [Cut.regions_get, hrs, List.getElem?_append_right (by decide)] at hb'
    obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hb'
    rw [h8 x hx] at hxe
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨rfl, rfl⟩ := hxe
    exact .inr (.inr ((inRange_iff hnw).mpr ⟨by omega, by omega⟩))

/-- **A sample's call of `duplex`**: from a leaf of a walk from a cut `A` of the samples after `j` draws, the
challenge's slot at `o` (`272(%rsp)` or `1216(%rsp)`), to `B` after `j + 1` draws, the challenge in ghosts
`80 + 3 j` on. -/
theorem sample_call (hD : DuplexSpec) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    (hDS : duplexStack + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n j o : Nat} (ho : o = 280 ∨ o = 1224)
    {A B : Cut2} {rest : List (Nat × Nat)} {p : Nat} (hrsA : A.rs = rsS ++ rest)
    (hrest : (rest = [(79, 384)] ∧ p = 9) ∨ (rest = [] ∧ p = 8)) (hlabA : A.labels = labsF) (hrsB : B.rs = rsW)
    (hbnB : B.born = [7, 8])
    (halB : B.aliases = [(.var 30, 7, 0), (.var 79, 8, 0)]) (hbdB : B.bounds = alignS)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A P g st) (hP : PSm rt σ0 m0 a Q n j g st.data)
    {lim : List (Nat × Nat × Nat)} (hlim : ∀ q ∈ lim, q = (0, 0, fsz) ∨ q = (7, 0, 8) ∨ (q.1 = 8 ∧ q.2.2 ≤ 384))
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call ProverAsm.Statement.TranscriptTier.duplexSym B.i))
    (hok : callOk2 [] [] (resD o j) A B p Sy lim (climD o) [] = true)
    (hcov : (A.dirty ++ lim ++ climD o).all (covered [] (exOf [] (resD o j)) A B) = true)
    (hw : writesWithin Sy lim = true) (hleaf : leafOk o Sy = true) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (PSm rt σ0 m0 a Q n (j + 1)) g' st2) st1 := by
  have hfz : fsz = 2464 := rfl
  have hDS' : duplexStack = 296 := rfl
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have ho' : o + 24 ≤ fsz := by rcases ho with rfl | rfl <;> decide
  obtain ⟨σ, hb, hfs, hlimbs⟩ := hP
  have hL := hb.1
  have hnbw := hb.2.2.2.1
  have hargs := hL.2.1
  have hdf := hL.1
  have hgr : (sampledN a.ps.sponge j).2.ground = none := sampledN_ground (.inl (pre_ps h).2.1)
  have h30 := g30_eq h hargs
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hrsA, List.getElem?_append_left (by decide)]; rfl
  have hb0 := region0 hA h0 (d := st.data)
  have hr7 : (A.envAt k g st.data).regions[7]? = some (psOf m0, 240) := by
    show (A.regions g)[7]? = _
    rw [Cut.regions_get, hrsA, List.getElem?_append_left (by decide), ← h30]
    rfl
  have h8 : ∀ x, rest[0]? = some x → x = (79, 384) := fun x hx => by
    rcases hrest with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hx
    exact hx.symm
  have hpsnw : NoWrap (psOf m0) 288 := (ps_region h).1.1
  unfold NoWrap at hpsnw
  -- the leaf
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hleaf
  obtain ⟨⟨⟨hrdiS, hrsiS⟩, hrspS⟩, htag⟩ := hleaf
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp := call_rsp hA h0 hm hrspS
  have hrdi : reg st1.data .rdi = outA m0 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdiS]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 _ = _
    rw [Env.base_eq hb0]
    unfold outA
    congr 1
  have hrsi : reg st1.data .rsi = psOf m0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsiS]
    exact h30
  have hO : (outA m0 o).toNat = (rspOf m0).toNat - fsz + o := by
    unfold outA
    rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  -- the walk: the frame, the ground's tag and `w`'s block
  have hwk := hm.sameOutside_within hA.wf hw
  have hcase := fun {p : BitVec 64} (hp : InLim (A.envAt k g st.data) lim p) =>
    lim_cases h hS hA hrsA h8 h30 hnbw.2.1 hlim hp
  have hs1 : SameOutside st.data.dmem st1.data.dmem (SampW m0 S g) := hwk.mono fun p hp => by
    rcases hcase hp with hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl (ProverAsm.Transcript.X64Tier.InRange.mono hx (by decide)))
    · exact .inr (.inr hx)
  have hb1 := psm_keep h hb hs1 hk1 (hm.df.trans hdf)
  have hrt1 := hb1.1.2.2.2.2.2.2.2.1
  have hfs1 : FsAt st1.data.dmem (psOf m0) (sampledN a.ps.sponge j).2 := by
    refine ProverAsm.Transcript.X64Tier.FsAt.retag hfs hgr (fun i hi => ?_) fun i hi8 hi => ?_
    · have hbw := hm.bytesAt_write hr7 (o := 0) (n := 8) (by decide) (v := .lit 0) fun t ht => by
        rw [Nat.zero_add]; exact htag t ht
      have e := hbw i (by simp only [List.length_map, List.length_range]; exact hi)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, List.getElem_map, List.getElem_range] at e
      rw [e]
      simp [Sym.eval, Sym.byteOf]
    · refine hwk _ fun hp => ?_
      have hpi : (psOf m0 + BitVec.ofNat 64 i).toNat = (psOf m0).toNat + i := toNat_add_ofNat _ _ (by omega)
      rcases hcase hp with hx | hx | hx
      · exact (ps_facts h (ps240_in (ProverAsm.Transcript.X64Tier.inRange_add _ hi))).2.1 hx
      · rw [inRange_iff (by omega), hpi] at hx
        omega
      · exact ps_not_new h hnbw (ps240_in (ProverAsm.Transcript.X64Tier.inRange_add _ hi)) hx
  -- `duplex`'s precondition
  have hPc := callee_rtPre h hDS hrsp hk0 hrt1
  have hpre : DuplexPre (sampledN a.ps.sponge j).2 st1.data := by
    refine ⟨hm.df.trans hdf, hPc.1, hb1.2.2.2.2.2.2, by rw [hrsi]; exact hfs1, ?_, ?_⟩
    · rw [hrdi]
      intro i hi
      have hf := (frame_byte h hS (o := o + i) (by simp only [ProverAsm.Statement.Transcript.scalarSize] at hi; omega)).1
      rw [outA, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hk0 _ hf
    · rw [hrdi, hrsi, ProverAsm.Transcript.X64Tier.disjoint4_iff]
      obtain ⟨⟨-, hpst⟩, -, -⟩ := ps_region h
      obtain ⟨⟨hrnw, hrst⟩, -, hpr⟩ := rc_region h
      have hR : (rspOf st1.data - BitVec.ofNat 64 duplexStack).toNat = (rspOf m0).toNat - 2760 := by
        rw [hrsp, toNat_sub_ofNat (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
        omega
      have hO' : (outA m0 o).toNat = (rspOf m0).toNat - 2464 + o := by rw [hO, hfz]
      have hif : (rspOf m0).toNat - S ≤ (rspOf m0).toNat - 2760 := by omega
      have h2464 : 2760 ≤ (rspOf m0).toNat := by omega
      unfold Apart at hpst hrst hpr
      unfold NoWrap at hrnw
      rw [toNat_sub_ofNat hS0] at hpst hrst
      simp only [ProverAsm.Statement.TranscriptTier.stackRegion, Apart, NoWrap, hR, hO',
        ProverAsm.Statement.Transcript.stateSize, ProverAsm.Statement.Transcript.scalarSize, rcSize, duplexStack]
        at hpr hrnw hrst ⊢
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  -- the call
  have hgr1 : (duplexed (sampledN a.ps.sponge j).2).ground = none := by
    have e := congrArg Prod.snd (sampledN_duplex hgr)
    simp only at e
    rw [← e]
    exact sampledN_ground (.inr (Nat.succ_pos j))
  refine Eventually.mono (At2.call (B := B) (H' := Hp σ0 m0) (P' := PSm rt σ0 m0 a Q n (j + 1)) hA hm hpc
    (hD (sampledN a.ps.sponge j).2) hpre rfl (σ := []) (res := []) (resM := resD o j) (p := p) (lim := lim)
    (clim := climD o) (cp := []) (Rc := scratch st1.data duplexStack) hok ?_) fun st2 h => ⟨_, h⟩
  rintro st2 ⟨hbytes2, hfs2, hso2, hsv2, hdf2⟩
  simp only [hrdi, hrsi] at hbytes2 hfs2 hso2
  set g' := gC [] [] (resD o j) (A.envAt k g st.data) st2.data with hg'
  -- `duplex`'s writes: the sponge, the challenge's slot, its stack
  have hout : ∀ {x : BitVec 64}, InRange (outA m0 o) ProverAsm.Statement.Transcript.scalarSize x →
      (rspOf m0).toNat - fsz + o ≤ x.toNat ∧ x.toNat < (rspOf m0).toNat - fsz + o + 24 := fun hx => by
    rw [inRange_iff (by rw [hO]; simp only [ProverAsm.Statement.Transcript.scalarSize]; omega), hO] at hx
    exact hx
  have hs2 : SameOutside st1.data.dmem st2.data.dmem (SampW m0 S g) := hso2.mono fun x hx => by
    rcases hx with hx | hx | hx
    · exact .inr (.inl hx)
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
      refine .inl ?_
      rw [outA, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (frame_byte h hS (by simp only [ProverAsm.Statement.Transcript.scalarSize] at hi; omega)).2.2
    · exact .inl (scratch_below h hDS hrsp hx).1
  have hb2 := psm_keep h hb1 hs2 hsv2.2 hdf2
  refine ⟨⟨fun x hx => ?_, fun x hx => .inl (callee_out h hDS hrsp hx), fun r b m hr i hi hsc => ?_, hsv2.2, hsv2.1⟩,
    (fun c hc => by cases hc), ?_, fun q hq => ?_, ?_,
    fun x hx => hx.elim (fun hx => .inl (covered_all (gC_gok _ _ _ _ _) hcov hx)) (fun hx => .inr (.inl hx)),
    σ, ⟨hb2.congr hQ fun i hi => gC_resD_lt _ _ (by omega), ?_, fun i hi => ?_⟩⟩
  · -- the frame of the call: the tag's bytes `0` before and after
    by_cases ht : InRange (psOf m0) 8 x
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists ht
      rw [ProverAsm.Transcript.X64Tier.FsAt.tag_zero hfs2 hgr1 i hi,
        ProverAsm.Transcript.X64Tier.FsAt.tag_zero hfs1 hgr i hi]
    · refine hso2 x fun hc => hx ?_
      rcases hc with hc | hc | hc
      · rw [inRange_iff (by simp only [ProverAsm.Statement.Transcript.stateSize]; omega)] at hc
        rw [inRange_iff (by omega)] at ht
        simp only [ProverAsm.Statement.Transcript.stateSize] at hc
        exact .inl ⟨(7, 8, 240), by simp [climD], _, _, hr7, by dsimp only; omega, by dsimp only; omega⟩
      · obtain ⟨h1, h2⟩ := hout hc
        exact .inl ⟨(0, o, o + 24), by simp [climD], _, _, hb0,
          by dsimp only; rw [toNat_sub_ofNat (by omega)]; omega,
          by dsimp only; rw [toNat_sub_ofNat (by omega)]; omega⟩
      · exact .inr (.inl hc)
  · -- the cut's regions are off `duplex`'s stack
    obtain ⟨hret, -⟩ := scratch_below h hDS hrsp hsc
    rcases Nat.lt_or_ge r 7 with h7 | h7
    · exact regs_off7 h hS hDS hA (rest := (30, 240) :: rest)
        (by rw [hrsA, rsS, List.append_assoc]; rfl) hlabA hrt1 hrsp r h7 b m hr i hi (.inr hsc)
    have hrA : (A.regions g)[r]? = some (b, m) := hr
    rcases hrest with ⟨rfl, -⟩ | ⟨rfl, -⟩
    swap
    · rw [Cut.regions_get, hrsA] at hrA
      rcases Nat.lt_or_ge r 8 with h8' | h8'
      · interval_cases r
        simp only [rsS, rsF_eq, List.cons_append, List.nil_append, List.append_nil, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrA
        obtain ⟨rfl, rfl⟩ := hrA
        rw [h30] at hret
        exact (ps_facts h (ps240_in (ProverAsm.Transcript.X64Tier.inRange_add _ hi))).2.1 hret
      · rw [List.getElem?_eq_none] at hrA
        · cases hrA
        · simp only [rsS, rsF_eq, List.length_append, List.length_cons, List.length_nil]; omega
    rw [Cut.regions_get, hrsA] at hrA
    rcases Nat.lt_or_ge r 9 with h9 | h9
    swap
    · rw [List.getElem?_eq_none] at hrA
      · cases hrA
      · simp only [rsS, rsF_eq, List.length_append, List.length_cons, List.length_nil]; omega
    interval_cases r
    · simp only [rsS, rsF_eq, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrA
      obtain ⟨rfl, rfl⟩ := hrA
      rw [h30] at hret
      exact (ps_facts h (ps240_in (ProverAsm.Transcript.X64Tier.inRange_add _ hi))).2.1 hret
    · simp only [rsS, rsF_eq, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrA
      obtain ⟨rfl, rfl⟩ := hrA
      obtain ⟨hm', hn'⟩ := ret_entry h hret
      rcases (hnbw.2.2 i hi).1 with ho | hu
      · exact hn' ho
      · unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hm'; cases hm'
  · -- `w`'s region: inherited, or new at the first call
    rcases hrest with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fresh2_none (by rw [hrsB]; decide)
    have hnb2 := hb2.2.2.2.1
    have e79 : g' 79 = g 79 := gC_resD_lt _ _ (by omega)
    have hreg : ∀ r < 8, (B.regions g')[r]? = (A.regions g)[r]? := fun r hr => by
      rw [Cut.regions_get, Cut.regions_get, hrsB, hrsA]
      interval_cases r <;> simp only [rsW, rsS, rsF_eq, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, hg'] <;>
        rw [gC_resD_lt _ _ (by omega)] <;> rfl
    refine fresh2_new (by rw [hrsB]; rfl) (by rw [hbnB]; decide)
      (show (B.regions g')[8]? = some (g 79, 384) by rw [Cut.regions_get, hrsB, ← e79]; rfl) hnb2.1 hnb2.2.1
      (fun r2 b2 n2 hne hb2' _ => ?_) fun i hi => ?_
    · have hr8 : r2 < 8 := by
        rcases Nat.lt_or_ge r2 9 with h | h
        · omega
        · rw [Cut.regions_get, hrsB, List.getElem?_eq_none (by rw [show rsW.length = 9 from rfl]; omega)] at hb2'
          cases hb2'
      rw [hreg r2 hr8] at hb2'
      rcases Nat.lt_or_ge r2 7 with h7 | h7
      · rw [regions_rsF hA (rest := (30, 240) :: []) (by rw [hrsA, rsS]; rfl) hlabA h7] at hb2'
        exact new_apart h hS hnb2 (by decide) hb2'
      · obtain rfl : r2 = 7 := by omega
        have e7 : (A.regions g)[7]? = some (psOf m0, 240) := hr7
        rw [e7, Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        refine Classical.byContradiction fun hap => ?_
        obtain ⟨x, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) (by decide) hap
        exact ps_not_new h hnb2 (ps240_in ((inRange_iff (by omega)).mpr ⟨h3, h4⟩))
          ((inRange_iff hnb2.2.1).mpr ⟨h1, h2⟩)
    · rcases (hnb2.2.2 i hi).1 with ho | hu
      · exact .inl (.inl ho)
      · exact .inr (Option.isNone_iff_eq_none.mp hu)
  · -- the aliases: the `FiatShamirState`'s and `w`'s bases
    rw [halB] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show g' 30 = (B.envAt k g' st2.data).base 7 + BitVec.ofInt 64 0
      rw [Env.base_eq (show (B.regions g')[7]? = some (g' 30, 240) by rw [Cut.regions_get, hrsB]; rfl)]
      simp
    · show g' 79 = (B.envAt k g' st2.data).base 8 + BitVec.ofInt 64 0
      rw [Env.base_eq (show (B.regions g')[8]? = some (g' 79, 384) by rw [Cut.regions_get, hrsB]; rfl)]
      simp
  · -- the aligned slots
    rw [hbdB]
    refine alignS_ok (m0 := m0) (Env.base_eq (show (B.regions g')[0]? = some (g' 17, fsz + 72) by
      rw [Cut.regions_get, hrsB]; rfl) |>.trans ?_) h.2.1 (by omega)
    rw [hg', gC_resD_lt _ _ (by omega)]
    exact base17 hA
  · -- the sponge after `j + 1` draws
    rw [sampledN_duplex hgr]
    exact hfs2
  · -- the challenges
    by_cases hij : i < j
    · rw [getD_sampledN_succ _ hij]
      intro t ht u hu
      rw [hg', gC_resD_lt _ _ (by omega)]
      exact hlimbs i hij t ht u hu
    · obtain rfl : i = j := by omega
      rw [getD_sampledN_last, sampled_none hgr]
      refine limbsAt_of (d := st2.data.dmem) (a := outA m0 o) (fun t ht => ?_) fun t ht => ?_
      · have hl := NativeProver.Transcript.length_toBytes (LeanVM.Protocol.Compile.challengeOf (duplexed (sampledN a.ps.sponge i).2).state)
        rw [hbytes2 t (by rw [hl]; exact ht), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [hl]; exact ht), Option.getD_some]
      · rw [hg', gC_resD_t _ _ ht, Env.base_eq hb0, outA, BitVec.add_assoc, ← BitVec.ofNat_add]


/-- **After `malloc`** (437): `w`'s block null, or the samples' facts before any draw. -/
def P437 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)
    (Q : (Nat → BitVec 64) → Prop) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 79 = 0 ∨ PSm rt σ0 m0 a Q n 0 g d

/-- **The first sample** (437 to 459): `w`'s block null panics, else the first call of `duplex`, `w`'s region born. -/
theorem step437 (hp : Placed code k) (hD : DuplexSpec) (h : BalancePre rt S σ0 T pool wp cell sc a m0)
    (hS : fsz ≤ S) (hDS : duplexStack + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c437 (P437 rt σ0 m0 a Q n) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS 1) (PSm rt σ0 m0 a Q n 1) g' st') st := by
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTargets) w437 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm w437_rsp (by decide) hpc).mono fun _ h => .inl h,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have h79 : g 79 ≠ 0 := nz_cond hc.1
  exact (sample_call hD h hS hDS hQ (o := 280) (.inl rfl) (A := c437) (B := cS 1) (rest := []) rfl
    (.inr ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl hA (hA.p.resolve_left h79) (by decide) hm hpc e437.1 e437.2.1 e437.2.2.1
    e437.2.2.2).mono fun _ h => .inr h

/-- **Sample `kk`'s step** (`1 ≤ kk ≤ 16`): from `cS kk`, the walk to the next call of `duplex`, then `B`. -/
theorem stepS (hp : Placed code k) (hD : DuplexSpec) (h : BalancePre rt S σ0 T pool wp cell sc a m0)
    (hS : fsz ≤ S) (hDS : duplexStack + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n kk o : Nat} (hk : 1 ≤ kk ∧ kk ≤ 16)
    (ho : o = 280 ∨ o = 1224) {B : Cut2} (hrsB : B.rs = rsW) (hbnB : B.born = [7, 8])
    (halB : B.aliases = [(.var 30, 7, 0), (.var 79, 8, 0)]) (hbdB : B.bounds = alignS) (hret : (cS kk).ret = B.i)
    {cs : List (SBool × Bool)} {Sy : SState}
    (hw : run code jumpTargets cutsS (cS kk).i (cS kk).S =
      some [⟨cs, Sy, .call ProverAsm.Statement.TranscriptTier.duplexSym B.i⟩])
    (hok : callOk2 [] [] (resD o kk) (cS kk) B 9 Sy (limS kk) (climD o) [] = true)
    (hcov : ((cS kk).dirty ++ limS kk ++ climD o).all (covered [] (exOf [] (resD o kk)) (cS kk) B) = true)
    (hwr : writesWithin Sy (limS kk) = true) (hleaf : leafOk o Sy = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS kk) (PSm rt σ0 m0 a Q n kk) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (PSm rt σ0 m0 a Q n (kk + 1)) g' st') st := by
  have hlim : ∀ q ∈ limS kk, q = (0, 0, fsz) ∨ q = (7, 0, 8) ∨ (q.1 = 8 ∧ q.2.2 ≤ 384) := fun q hq => by
    simp only [limS, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨rfl, by dsimp only; omega⟩)
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTargets) hw ⟨?_, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ =>
    sample_call hD h hS hDS hQ ho (A := cS kk) (B := B) (rest := [(79, 384)]) rfl (.inl ⟨rfl, rfl⟩) rfl hrsB hbnB
      halB hbdB hA hA.p hlim hm hpc hok hcov hwr hleaf, trivial⟩
  show (Host.addrOf (k + (cS kk).ret)).toBitVec = (Host.addrOf (k + B.i)).toBitVec
  rw [hret]

/-- **Sample `kk`'s step** (`1 ≤ kk ≤ 15`): from `cS kk` to `cS (kk + 1)`. -/
theorem stepMid (hp : Placed code k) (hD : DuplexSpec) (h : BalancePre rt S σ0 T pool wp cell sc a m0)
    (hS : fsz ≤ S) (hDS : duplexStack + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n kk : Nat} (hk : 1 ≤ kk ∧ kk ≤ 15)
    {cs : List (SBool × Bool)} {Sy : SState}
    (hw : run code jumpTargets cutsS (cS kk).i (cS kk).S =
      some [⟨cs, Sy, .call ProverAsm.Statement.TranscriptTier.duplexSym (cS (kk + 1)).i⟩])
    (he : callOk2 [] [] (resD 280 kk) (cS kk) (cS (kk + 1)) 9 Sy (limS kk) (climD 280) [] = true ∧
      ((cS kk).dirty ++ limS kk ++ climD 280).all (covered [] (exOf [] (resD 280 kk)) (cS kk) (cS (kk + 1))) = true ∧
      writesWithin Sy (limS kk) = true ∧ leafOk 280 Sy = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS kk) (PSm rt σ0 m0 a Q n kk) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS (kk + 1)) (PSm rt σ0 m0 a Q n (kk + 1)) g' st') st :=
  (stepS hp hD h hS hDS hQ ⟨hk.1, by omega⟩ (.inl rfl) rfl rfl rfl rfl
    (by show (if kk < 16 then 459 + 20 * kk else 776) = 439 + 20 * (kk + 1)
        simp only [show kk < 16 by omega, ↓reduceIte]; omega)
    hw he.1 he.2.1 he.2.2.1 he.2.2.2 hA).mono fun _ h => .inr h

/-- **The samples** (437 to 776): from `c437`, at `cB` after seventeen draws (`w`'s sixteen and `β`), or a stop. -/
theorem samples_step (hp : Placed code k) (hD : DuplexSpec) (h : BalancePre rt S σ0 T pool wp cell sc a m0)
    (hS : fsz ≤ S) (hDS : duplexStack + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c437 (P437 rt σ0 m0 a Q n) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) cB (PSm rt σ0 m0 a Q n 17) g' st') st := by
  have step := fun {kk : Nat} (hk : 1 ≤ kk ∧ kk ≤ 15) {cs : List (SBool × Bool)} {Sy : SState} hw he
    {g : Nat → BitVec 64} {st : MachineState} hA =>
    stepMid hp hD h hS hDS hQ (n := n) (kk := kk) (cs := cs) (Sy := Sy) hk hw he (g := g) (st := st) hA
  refine Eventually.bind (step437 hp hD h hS hDS hQ hA)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨le_refl _, by decide⟩ wS1 eS1 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS2 eS2 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS3 eS3 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS4 eS4 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS5 eS5 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS6 eS6 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS7 eS7 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS8 eS8 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS9 eS9 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS10 eS10 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS11 eS11 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS12 eS12 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS13 eS13 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS14 eS14 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS15 eS15 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  exact (stepS hp hD h hS hDS hQ ⟨by decide, le_refl _⟩ (.inr rfl) rfl rfl rfl rfl rfl wS16 eS16.1 eS16.2.1
    eS16.2.2.1 eS16.2.2.2 hB).mono fun _ r => .inr r

/-- **The round constants as at the entry** at a cut whose regions begin with the start's and whose dirty ranges lie
in the frame, the result or a born region. -/
theorem rc_kept (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c P g st) {rest : List (Nat × Nat)}
    (hrs : c.rs = rsF ++ rest) (hl : c.labels = labsF)
    (hd : ∀ q ∈ c.dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨
      (q.1 ∈ c.born ∧ ∃ j n, c.rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n)) : RcAt st.data.dmem := by
  intro i hi
  have hi' : i < rcSize := (show ProverAsm.Statement.Keccak.rcBytes.length = rcSize from rfl) ▸ hi
  obtain ⟨hoff, hown, -⟩ := rc_region h
  have hin : InRange rcAddr rcSize (rcAddr + BitVec.ofNat 64 i) := ProverAsm.Transcript.X64Tier.inRange_add _ hi'
  have hret := offStack_not_ret h hoff hi'
  have hm0 := (pre_ps h).2.2 i hi
  have hmap : (m0.dmem.get? (rcAddr + BitVec.ofNat 64 i)).isSome := by rw [hm0]; rfl
  have hreg := pre_regsRc h
  have hapx : ∀ x ∈ preRs m0 a, ¬InRange x.1 x.2 (rcAddr + BitVec.ofNat 64 i) := fun x hx =>
    have hx' : x ∈ preRs m0 a ++ balanceBlocks m0 a ++ ProverAsm.Statement.tableRegions ProverAsm.Statement.Bus.balanceRodata :=
      List.mem_append_left _ (List.mem_append_left _ hx)
    not_inRange_of_apart ((List.pairwise_append.mp hreg.2).2.2 x hx' _ (List.mem_singleton_self _))
      (hreg.1 x (List.mem_append_left _ hx')).1.1 hoff.1 hin
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsc0, -⟩ := id h
  have hsc : ¬InRegions (sc.regions T) (rcAddr + BitVec.ofNat 64 i) := fun hs =>
    hsc0 _ hs ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hin⟩
  have hpool := ((pre_safe h) (rcAddr, rcSize)
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) i hi').2
  rw [← hm0]
  refine byte_kept h hS hA hrs hl hd (fun ⟨x, hx, hq⟩ => hapx x ?_ hq) (hown i hi') hret
    (not_out_of (hown i hi') hsc hpool (fun ⟨x, hx, hq⟩ => hapx x
      (List.mem_append_right _ (List.mem_cons_of_mem _ hx)) hq) hret hmap) hmap
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- **`LysAt` across a leaf that writes the entry's stack, then a call into the runtime** (`RtPost`, its gift on the
entry's stack), the live blocks kept: the tuples' and the layouts' blocks none of their bytes. -/
theorem LysAt.rtCall (h : BalancePre rt S σ0 T pool wp cell sc a m0) {Sr : Nat} (hSr : Sr + fsz ≤ S) {n l : Nat}
    {σ σ2 : RtState} {g : Nat → BitVec 64} {d d1 d2 : MachineData} (hL : LysAt rt σ0 m0 a n l σ g d)
    (hs1 : SameOutside d.dmem d1.dmem (scratchRet m0 S)) (hk1 : Kept d.dmem d1.dmem)
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ2 G d1 d2)
    (hG : ∀ x, G x → scratchRet m0 S x) (hrt2 : RtAt rt σ0 m0 σ2 d2) (hlive : ∀ b ∈ σ.live, b ∈ σ2.live)
    (hdf : d2.df = false) : LysAt rt σ0 m0 a n l σ2 g d2 := by
  obtain ⟨-, hargs, h33, h16, h27, h40, htup, hrt, hlv, hnb33, hlays⟩ := hL
  have hnr : ∀ {x : BitVec 64}, (σ0.own x ∨ Unm m0 x) → ¬scratchRet m0 S x := fun hx hr => by
    obtain ⟨hm, hn⟩ := ret_entry h hr
    rcases hx with ho | hu
    · exact hn ho
    · unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hm; cases hm
  have hbyte : ∀ {b : BitVec 64} {m : Nat}, NewBlk σ0 m0 σ d b m → ∀ i < m,
      d2.dmem.get? (b + BitVec.ofNat 64 i) = d.dmem.get? (b + BitVec.ofNat 64 i) := fun hb i hi =>
    (hpost.2.2.2.1 _ fun hc => by
      rcases hc with ho | hsc | hg | hu
      · exact (hb.2.2 i hi).2 ho
      · exact hnr (hb.2.2 i hi).1 (scratch_below h hSr hd hsc).1
      · exact hnr (hb.2.2 i hi).1 (hG _ hg)
      · have := hk1 _ (hb.1 i hi); rw [Option.isNone_iff_eq_none.mp hu] at this; cases this).trans
      (hs1 _ (hnr (hb.2.2 i hi).1))
  have hnew : ∀ {b : BitVec 64} {m : Nat}, NewBlk σ0 m0 σ d b m → NewBlk σ0 m0 σ2 d2 b m := fun {b m} hb =>
    ⟨fun i hi => by rw [hbyte hb i hi]; exact hb.1 i hi, hb.2.1, fun i hi => ⟨(hb.2.2 i hi).1, fun ho => by
      rcases hpost.2.2.2.2.1 _ ho with h1 | h1 | h1
      · exact (hb.2.2 i hi).2 h1
      · have := hk1 _ (hb.1 i hi); rw [Option.isNone_iff_eq_none.mp h1] at this; cases this
      · exact hnr (hb.2.2 i hi).1 (hG _ h1)⟩⟩
  refine ⟨hdf, hargs, h33, h16, h27, h40, fun j hj => ?_, hrt2, hlive _ hlv, hnew hnb33, fun j hj => ?_⟩
  · obtain ⟨t1, t2⟩ := htup j hj
    refine ⟨UsizeAt.of_eq t1 fun i hi => ?_, UsizeAt.of_eq t2 fun i hi => ?_⟩ <;>
      (rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hbyte hnb33 _ (by omega))
  · obtain ⟨l0, l2, l3, lu, lb⟩ := hlays j hj
    refine ⟨l0, l2, l3, LayoutOf.StackOffsets.UsizesAt.of_eq lu fun i hi => ?_,
      lb.imp id fun hb => ⟨hlive _ hb.1, hnew hb.2⟩⟩
    rw [offsets_len] at hi
    rcases lb with he | ⟨-, hb⟩
    · rw [he] at hi; exact absurd hi (Nat.not_lt_zero _)
    · exact hbyte hb i hi

/-- **After `check_bus_shape`** (432): the three layouts, and `Q`. -/
def P432 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)
    (Q : (Nat → BitVec 64) → Prop) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PLy rt σ0 m0 a n 3 g d ∧ Q g

omit [Host] in
theorem gC_rax79 [Kraken.Labels] (env : Env) (d : MachineData) {i : Nat} (hi : i ≠ 79) :
    gC [] [(.rax, 79)] [] env d i = env.vars i := by
  have hf : ([(Reg64.rax, 79)] : List (Reg64 × Nat)).find? (fun q => q.2 == i) = none := by
    simp only [List.find?_cons, List.find?_nil]
    rw [show (79 == i) = false from beq_false_of_ne (Ne.symm hi)]
  unfold gC
  rw [hf, List.find?_nil]
  rfl

/-- **`w`'s `malloc`** (432 to 437): `w`'s block, null or a new live block apart from the others. -/
theorem malloc432 (hp : Placed code k) {Sr : Nat} (hmal : MallocSpec rt Sr)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) (hSr : Sr + fsz ≤ S)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c432 (P432 rt σ0 m0 a Q n) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c437 (P437 rt σ0 m0 a Q n) g' st') st := by
  have hfz : fsz = 2464 := rfl
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨⟨σ, hL, hpk⟩, hq⟩ := hA.p
  have hrc := rc_kept h hS hA (rest := [(30, 240)]) rfl rfl fun q hq => by
    simp only [c432, dirtyF, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr (.inl ⟨rfl, le_refl _⟩)
    · exact .inr (.inr ⟨by decide, 30, 240, rfl, le_refl _⟩)
  have hfs : FsAt st.data.dmem (psOf m0) a.ps.sponge := by
    obtain ⟨B, hB, hat⟩ := (pre_ps h).1.1
    refine ⟨B, hB, fun i hi => ?_⟩
    have h240 := ProverAsm.Transcript.X64Tier.stateBytes_length hB
    rw [hpk.2 _ (ps240_in (ProverAsm.Transcript.X64Tier.inRange_add _ (by omega))), hat i hi]
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTargets) w432 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have h0 : c432.rs[0]? = some (17, fsz + 72) := rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hw : writesWithin w432.S0 [(0, 0, fsz)] = true := e432.2.2
  have hrsp := call_rsp hA h0 hm w432_args.2
  have hs1 := hm.sameOutside_within hA.wf hw
  have hrt1 := rtAt_leaf h hS hA h0 hm hw hL.2.2.2.2.2.2.2.1
  have hs1 : SameOutside st.data.dmem st1.data.dmem (scratchRet m0 S) :=
    (hm.sameOutside_within hA.wf hw).mono fun p hp => (frame_lim h hS hA h0 hp).1
  have h30 := g30_eq h hL.2.1
  have hPc := callee_rtPre h hSr hrsp hk0 hrt1
  have hrdi : (reg st1.data .rdi).toNat = 384 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ w432_args.1]; rfl
  have hreg : ∀ (r : Nat) (b : BitVec 64) (m : Nat), (c432.envAt k g st.data).regions[r]? = some (b, m) →
      ∀ i < m, ¬σ.own (b + BitVec.ofNat 64 i) ∧ (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) := by
    intro r b m hr i hi
    have hrA : (c432.regions g)[r]? = some (b, m) := hr
    rcases Nat.lt_or_ge r 7 with h7 | h7
    · have hr' : (startRegions m0)[r]? = some (b, m) := by
        rw [← regions_rsF hA (rest := [(30, 240)]) rfl rfl h7]; exact hrA
      obtain ⟨hno, hst⟩ := start_regions_ok h hS r b m hr' i hi
      exact ⟨entry_not_own hrt1 (((start_facts h hS).1 _ (List.mem_of_getElem? hr')).2.1 i hi) hno, hst⟩
    rcases Nat.lt_or_ge r 8 with h8 | h8
    · obtain rfl : r = 7 := by omega
      rw [Cut.regions_get] at hrA
      simp only [c432, rsS, rsF_eq, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrA
      obtain ⟨rfl, rfl⟩ := hrA
      rw [h30]
      have hp := ps240_in (a := a) (ProverAsm.Transcript.X64Tier.inRange_add (psOf m0) hi)
      exact ⟨ps_not_own h hrt1 hp, .inr (ps_facts h hp).2.1⟩
    · rw [Cut.regions_get, List.getElem?_eq_none] at hrA
      · cases hrA
      · simp only [c432, rsS, rsF_eq, List.length_append, List.length_cons, List.length_nil]; omega
  refine Eventually.mono (At2.call (B := c437) (H' := Hp σ0 m0) (P' := P437 rt σ0 m0 a Q n) hA hm hpc (hmal σ)
    ⟨hPc, hm.df.trans hL.1⟩ rfl (σ := []) (res := [(.rax, 79)]) (resM := []) (p := 8) (lim := limE) (clim := [])
    (cp := []) (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ False ∨ (st1.data.dmem.get? q).isNone) e432.1 ?_)
    fun st2 h2 => ⟨_, h2⟩
  rintro st2 ⟨⟨σ1, hal⟩, hdf2⟩
  have hpost := hal.1
  rw [hrdi] at hal
  set g' := gC [] [(.rax, 79)] [] (c432.envAt k g st.data) st2.data with hg'
  have e' : ∀ i, i ≠ 79 → g' i = g i := fun i hi => gC_rax79 _ _ hi
  have e79 : g' 79 = reg st2.data .rax := by simp [hg', gC]
  have hrt2 : RtAt rt σ0 m0 σ1 st2.data := ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun x hx => by
    rcases hpost.2.2.2.2.1 x hx with h1 | h1 | h1
    · exact hrt1.2.2 x h1
    · exact .inr (unm_of_kept hk0 h1)
    · exact h1.elim⟩
  have hlive : ∀ b ∈ σ.live, b ∈ σ1.live := fun b hb => by
    rcases hal.2 with ⟨-, hl⟩ | ⟨-, -, -, hl⟩ <;> rw [hl]
    · exact hb
    · exact List.mem_cons_of_mem _ hb
  have hpk2 := (hpk.leaf h hS hA h0 hm hw).rtCall h hSr hrt1 hrsp hpost (fun _ _ h => h) hlive hk0
  refine ⟨rt_call_eff h hSr hA h0 hrsp hk1 hrt1 hpost (fun _ h => h.elim) (fun _ _ _ _ _ _ h => h) hreg,
    (fun c hc => by cases hc), fresh2_none (by decide), fun q hq => ?_, ?_,
    fun x hx => hx.elim (fun hx => .inl (covered_all (ex := exOf [(.rax, 79)] []) (gC_gok _ _ _ _ _)
      (by rw [List.append_nil]; exact e432.2.1) hx)) (fun hx => .inr (.inl hx)), ?_⟩
  · simp only [c437, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    show g' 30 = (c437.envAt k g' st2.data).base 7 + BitVec.ofInt 64 0
    rw [Env.base_eq (show (c437.regions g')[7]? = some (g' 30, 240) by rw [Cut.regions_get]; rfl)]
    simp
  · refine alignS_ok (m0 := m0) (Env.base_eq (show (c437.regions g')[0]? = some (g' 17, fsz + 72) by
      rw [Cut.regions_get]; rfl) |>.trans ?_) h.2.1 (by omega)
    rw [e' 17 (by decide)]
    exact base17 hA
  rcases hal.2 with ⟨h0', -⟩ | ⟨h0', hH, -, hl⟩
  · exact .inl (e79.trans h0')
  have hnbw : NewBlk σ0 m0 σ1 st2.data (g' 79) 384 := by
    rw [e79]
    refine ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩
    rcases (hH.2.2 i hi).1 with h1 | h1 | h1
    · exact hrt1.2.2 _ h1
    · exact .inr (unm_of_kept hk0 h1)
    · exact h1.elim
  have hdis : ∀ b ∈ σ.live, Apart b.1 b.2 (g' 79) 384 := by
    have := hrt2.2.1.1.2.1
    unfold LiveDisjoint at this
    rw [hl] at this
    intro b hb
    rw [e79]
    exact apart_flip ((List.pairwise_cons.mp this).1 b hb)
  have hL2 := (hL.rtCall h hSr hs1 (hm.kept_ro hA.wf) hrsp hpost (fun _ h => h.elim) hrt2 hlive hdf2).congr
    (le_refl _) fun i hi => e' i (by omega)
  refine .inr ⟨σ1, ⟨hL2, hpk2.s, by rw [e79, hl]; exact List.mem_cons_self, hnbw,
    ⟨by rw [e' 33 (by decide)]; exact hdis _ hL.2.2.2.2.2.2.2.2.1, fun l hl hne => by
      rw [e' _ (by omega)]; exact hdis _ ((hL.2.2.2.2.2.2.2.2.2.2 l hl).2.2.2.2.resolve_left hne).1⟩,
    hQ g g' (fun i hi => e' i (by omega)) hq, fun i hi => ?_⟩, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · have hi' : i < rcSize := (show ProverAsm.Statement.Keccak.rcBytes.length = rcSize from rfl) ▸ hi
    obtain ⟨hoff, hown, -⟩ := rc_region h
    have hmap : (m0.dmem.get? (rcAddr + BitVec.ofNat 64 i)).isSome := by rw [(pre_ps h).2.2 i hi]; rfl
    have hret := offStack_not_ret h hoff hi'
    refine (hpost.2.2.2.1 _ fun hc => ?_).trans ((hs1 _ hret).trans (hrc i hi))
    rcases hc with ho | hsc | hg | hu
    · exact entry_not_own hrt1 hmap (hown i hi') ho
    · exact hret (scratch_below h hSr hrsp hsc).1
    · exact hg
    · have := hk0 _ hmap; rw [Option.isNone_iff_eq_none.mp hu] at this; cases this
  · show FsAt st2.data.dmem (psOf m0) a.ps.sponge
    obtain ⟨B, hB, hat⟩ := (pre_ps h).1.1
    refine ⟨B, hB, fun i hi => ?_⟩
    have h240 := ProverAsm.Transcript.X64Tier.stateBytes_length hB
    rw [hpk2.2 _ (ps240_in (ProverAsm.Transcript.X64Tier.inRange_add _ (by omega))), hat i hi]

/-- **The samples from `check_bus_shape`** (432 to 776): `w`'s block, then seventeen draws, or a stop. -/
theorem samples_from432 (hp : Placed code k) {Sr : Nat} (hmal : MallocSpec rt Sr) (hD : DuplexSpec)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) (hSr : Sr + fsz ≤ S)
    (hDS : duplexStack + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c432 (P432 rt σ0 m0 a Q n) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) cB (PSm rt σ0 m0 a Q n 17) g' st') st :=
  Eventually.bind (malloc432 hp hmal h hS hSr hQ hA) fun _ ⟨_, hB⟩ => samples_step hp hD h hS hDS hQ hB

end

end

end ProverAsm.Bus.X64.Balance
