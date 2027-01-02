module

public import ProverAsm.Bus.X64.Balance.LayoutsStep
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.LayoutsStep
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `leaf::prove_balance`: the block of `w` (432 to 437)

`malloc432`: from the end of `check_bus_shape` (`c432`), `malloc(384)` gives `w`'s block, null or a new live block apart
from the tuples' and the layouts' (`P437`); `samples_from432` goes on to `cB`. `rc_kept`: the round constants are as at
the entry at a cut over the start's regions.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64
open ProverAsm.Statement.TranscriptTier (FsAt RcAt rcSize duplexStack DuplexSpec)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance

local notation "rcAddr" => ProverAsm.Statement.TranscriptTier.rcAddr

set_option Elab.async false

@[expose] public section

/-- **After `check_bus_shape`** (432): R9 `40 n` (ghost 78), R14 the push layout's `μ` (45); `malloc` returns to
437. -/
def c432 : Cut2 where
  i := 432
  rs := rsS
  regs := [(.rsp, .ptr 0 8), (.r9, .var 78), (.r12, .var 4), (.r13, .var 40), (.r14, .var 45), (.r15, .var 2),
    (.rbp, .var 8)]
  words := sampW
  dirty := dirtyE ++ [(7, 0, 240)]
  born := [7]
  aliases := [(.var 30, 7, 0)]
  labels := labsF
  ro := roF
  ret := 437

/-- The cuts of the samples' walks. -/
def cutsS : List Nat := cutsA ++ [432]

sym_walk w432 := run code jumpTargets cutsS c432.i c432.S

theorem e432 : callOk2 [] [(.rax, 79)] [] c432 c437 8 w432.S0 limE [] [] = true ∧
    (c432.dirty ++ limE).all (covered [] (exOf [(.rax, 79)] []) c432 c437) = true ∧
    writesWithin w432.S0 limE = true := by decide +kernel

/-- `malloc`'s call after `check_bus_shape`: RDI `w`'s 384 bytes, RSP the frame's base. -/
theorem w432_args : w432.S0.reg .rdi = some (.lit 384) ∧ w432.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData}

/-- **The round constants as at the entry** at a cut whose regions begin with the start's and whose dirty ranges lie
in the frame, the result or a born region. -/
theorem rc_kept (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) {rest : List (Nat × Nat)}
    (hrs : c.rs = rsF ++ rest) (hl : c.labels = labsF)
    (hd : ∀ q ∈ c.dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨
      (q.1 ∈ c.born ∧ ∃ j n, c.rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n)) : RcAt st.data.dmem := by
  intro i hi
  have hi' : i < rcSize := (show ProverAsm.Statement.Keccak.rcBytes.length = rcSize from rfl) ▸ hi
  obtain ⟨hoff, hown, -⟩ := rc_region h.toBalanceEntry
  have hin : InRange rcAddr rcSize (rcAddr + BitVec.ofNat 64 i) := ProverAsm.Transcript.X64Tier.inRange_add _ hi'
  have hret := offStack_not_ret h.toBalanceEntry hoff hi'
  have hm0 := (pre_ps h.toBalanceEntry).2.2 i hi
  have hmap : (m0.dmem.get? (rcAddr + BitVec.ofNat 64 i)).isSome := by rw [hm0]; rfl
  have hapx : ∀ x ∈ preRs m0 a, ¬InRange x.1 x.2 (rcAddr + BitVec.ofNat 64 i) := fun x hx =>
    not_inRange_of_apart ((List.pairwise_append.mp h.regions.2).2.2 x hx _ (List.mem_singleton_self _))
      (h.regions.1 x (List.mem_append_left _ hx)).1.1 hoff.1 hin
  rw [← hm0]
  refine byte_kept h.toBalanceEntry hS hA hrs hl hd (fun ⟨x, hx, hq⟩ => hapx x ?_ hq) (hown i hi') hret
    (not_out_of (hown i hi') (fun ⟨x, hx, hq⟩ => hapx x
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) hq) hret hmap) hmap
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- **`LysAt` across a leaf that writes the entry's stack, then a call into the runtime** (`RtPost`, its gift on the
entry's stack), the live blocks kept: the tuples' and the layouts' blocks none of their bytes. -/
theorem LysAt.rtCall (h : BalanceEntry rt S σ0 a m0) {Sr : Nat} (hSr : Sr + fsz ≤ S) {n l : Nat}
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
    refine ⟨l0, l2, l3, usizesAt_of_eq lu fun i hi => ?_,
      lb.imp id fun hb => ⟨⟨hlive _ hb.1.1, hb.1.2⟩, hnew hb.2⟩⟩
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
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) (hSr : Sr + fsz ≤ S)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 79, g' i = g i) → Q g → Q g') {n : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c432 (P432 rt σ0 m0 a Q n) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ c, Reaches st c ∧ Returned k 436 "malloc" c st' ∧ ∃ g',
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c437 (P437 rt σ0 m0 a Q n) g' st' (rtRel σ0.own)) st := by
  have hfz : fsz = 2464 := rfl
  obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
  obtain ⟨⟨σ, hL, hpk⟩, hq⟩ := hA.p
  have hrc := rc_kept h hS hA (rest := [(30, 240)]) rfl rfl fun q hq => by
    simp only [c432, dirtyE, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr (.inr ⟨by decide, 30, 240, rfl, le_refl _⟩)
  have hfs : FsAt st.data.dmem (psOf m0) a.ps.sponge := by
    obtain ⟨B, hB, hat⟩ := (pre_ps h.toBalanceEntry).1.1
    refine ⟨B, hB, fun i hi => ?_⟩
    have h240 := ProverAsm.Transcript.X64Tier.stateBytes_length hB
    rw [hpk.2.1 _ (ps240_in (ProverAsm.Transcript.X64Tier.inRange_add _ (by omega))), hat i hi]
  refine At2.walkReach hp hA (cuts := cutsS) (jt := jumpTargets) w432 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ hreach => ?_, trivial⟩
  have h0 : c432.rs[0]? = some (17, fsz + 72) := rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hw : writesWithin w432.S0 [(0, 0, fsz)] = true := e432.2.2
  have hrsp := call_rsp hA h0 hm w432_args.2
  have hs1 := hm.sameOutside_within hA.wf hw
  have hrt1 := rtAt_leaf h.toBalanceEntry hS hA h0 hm hw hL.2.2.2.2.2.2.2.1
  have hs1 : SameOutside st.data.dmem st1.data.dmem (scratchRet m0 S) :=
    (hm.sameOutside_within hA.wf hw).mono fun p hp => (frame_lim h.toBalanceEntry hS hA h0 hp).1
  have h30 := g30_eq h.toBalanceEntry hL.2.1
  have hPc := callee_rtPre h.toBalanceEntry hSr hrsp hk0 hrt1
  have hrdi : (reg st1.data .rdi).toNat = 384 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ w432_args.1]; rfl
  have hreg : ∀ (r : Nat) (b : BitVec 64) (m : Nat), (c432.envAt k g st.data).regions[r]? = some (b, m) →
      ∀ i < m, ¬σ.own (b + BitVec.ofNat 64 i) ∧ (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) := by
    intro r b m hr i hi
    have hrA : (c432.regions g)[r]? = some (b, m) := hr
    rcases Nat.lt_or_ge r 7 with h7 | h7
    · have hr' : (startRegions m0)[r]? = some (b, m) := by
        rw [← regions_rsF hA (rest := [(30, 240)]) rfl rfl h7]; exact hrA
      obtain ⟨hno, hst⟩ := start_regions_ok h.toBalanceEntry hS r b m hr' i hi
      exact ⟨entry_not_own hrt1 (((start_facts h.toBalanceEntry hS).1 _ (List.mem_of_getElem? hr')).2.1 i hi) hno, hst⟩
    rcases Nat.lt_or_ge r 8 with h8 | h8
    · obtain rfl : r = 7 := by omega
      rw [Cut.regions_get] at hrA
      simp only [c432, rsS, rsF_eq, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrA
      obtain ⟨rfl, rfl⟩ := hrA
      rw [h30]
      have hp := ps240_in (a := a) (ProverAsm.Transcript.X64Tier.inRange_add (psOf m0) hi)
      exact ⟨ps_not_own h.toBalanceEntry hrt1 hp, .inr (ps_facts h.toBalanceEntry hp).2.1⟩
    · rw [Cut.regions_get, List.getElem?_eq_none] at hrA
      · cases hrA
      · simp only [c432, rsS, rsF_eq, List.length_append, List.length_cons, List.length_nil]; omega
  refine Eventually.mono (eventually_reaches (At2.call (B := c437) (H' := Hp σ0 m0) (P' := P437 rt σ0 m0 a Q n) hA hm hpc (hmal σ)
    ⟨hPc, by rw [hrdi]; decide, ProverAsm.Runtime.CallRule.of_sub h.toBalanceEntry.align hrsp (by decide) (hm.df.trans hL.1)⟩ rfl (σ := []) (res := [(.rax, 79)]) (resM := []) (p := 8) (lim :=
      limE) (clim := [])
    (cp := []) (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ False ∨ (st1.data.dmem.get? q).isNone) e432.1 ?_))
    fun st2 ⟨h2, hr2⟩ => ⟨st1, hreach, ⟨hpc.1, hpc.2, hr2, h2.pc.trans hpc.2.symm, by rw [cut_rsp h2 rfl rfl, hrsp]⟩, _, h2⟩
  rintro st2 ⟨⟨σ1, hal⟩, hdf2⟩
  have hpost := hal.1
  rw [hrdi] at hal
  set g' := gC [] [(.rax, 79)] [] (c432.envAt k g st.data) st2.data with hg'
  have e' : ∀ i, i ≠ 79 → g' i = g i := fun i hi => gC_rax79 _ _ hi
  have e79 : g' 79 = reg st2.data .rax := by simp [hg', gC]
  have hrt2 : RtAt rt σ0 m0 σ1 st2.data := ⟨hpost.2.1, ⟨hpost.2.2.1, hrt1.call hpost⟩, fun x hx => by
    rcases hpost.2.2.2.2.1 x hx with h1 | h1 | h1
    · exact hrt1.2.2 x h1
    · exact hk0.isNoneRt h1
    · exact h1.elim⟩
  have hlive : ∀ b ∈ σ.live, b ∈ σ1.live := fun b hb => by
    rcases hal.2.1 with ⟨-, hl, -⟩ | ⟨-, -, -, hl⟩ <;> rw [hl]
    · exact hb
    · exact List.mem_cons_of_mem _ hb
  have hpk2 := (hpk.leaf h.toBalanceEntry hS hA h0 hm hw).rtCall h.toBalanceEntry hSr hrt1 hrsp hpost (fun _ _ h => h)
      hlive hk0 hal.2.2 fun b hb => by
        rcases hal.2.1 with ⟨-, hl, -⟩ | ⟨-, hH, -, hl⟩ <;> rw [hl] at hb
        · exact .inl hb
        rcases List.mem_cons.mp hb with rfl | hb
        swap
        · exact .inl hb
        refine .inr fun x hx => ?_
        obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
        rcases (hH.2.2 i hi).1 with h1 | h1 | h1
        · exact hrt1.2.2 _ h1
        · exact hk0.isNoneRt h1
        · exact h1.elim
  refine ⟨rt_call_eff h.toBalanceEntry hSr hA h0 hrsp hk1 hrt1 hpost (fun _ h => h.elim) (fun _ _ _ _ _ _ h => h) hreg,
    (fun c hc => by cases hc), fresh2_none (by rw [show c437.rs = rsS from rfl, rsS_eq]; decide), fun q hq => ?_, ?_,
    fun x hx => hx.elim (fun hx => .inl (covered_all (ex := exOf [(.rax, 79)] []) (gC_gok _ _ _ _ _)
      (by rw [List.append_nil]; exact e432.2.1) hx)) (fun hx => .inr (.inl hx)), ?_⟩
  · simp only [c437, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    show g' 30 = (c437.envAt k g' st2.data).base 7 + BitVec.ofInt 64 0
    rw [Env.base_eq (show (c437.regions g')[7]? = some (g' 30, 240)
        by rw [Cut.regions_get, show c437.rs = rsS from rfl, rsS_eq]; rfl)]
    simp
  · refine alignS_ok (m0 := m0) (Env.base_eq (show (c437.regions g')[0]? = some (g' 17, fsz + 72) by
      rw [Cut.regions_get, show c437.rs = rsS from rfl, rsS_eq]; rfl) |>.trans ?_) h.align (by omega)
    rw [e' 17 (by decide)]
    exact base17 hA
  rcases hal.2.1 with ⟨h0', -, hr⟩ | ⟨h0', hH, -, hl⟩
  · exact .inl ⟨e79.trans h0', hr⟩
  have hnbw : NewBlk σ0 m0 σ1 st2.data (g' 79) 384 := by
    rw [e79]
    refine ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩
    rcases (hH.2.2 i hi).1 with h1 | h1 | h1
    · exact hrt1.2.2 _ h1
    · exact hk0.isNoneRt h1
    · exact h1.elim
  have hdis : ∀ b ∈ σ.live, Apart b.1 b.2 (g' 79) 384 := by
    have := hrt2.2.1.1.2.1
    unfold LiveDisjoint at this
    rw [hl] at this
    intro b hb
    rw [e79]
    exact apart_flip ((List.pairwise_cons.mp this).1 b hb)
  have hL2 := (hL.rtCall h.toBalanceEntry hSr hs1 (hm.kept_ro hA.wf) hrsp hpost (fun _ h => h.elim) hrt2 hlive
      hdf2).congr
    (le_refl _) fun i hi => e' i (by omega)
  refine .inr ⟨by rw [e79]; exact h0', σ1, ⟨hL2, hpk2.s, by rw [e79, hl]; exact List.mem_cons_self, hnbw,
    ⟨by rw [e' 33 (by decide)]; exact hdis _ hL.2.2.2.2.2.2.2.2.1, fun l hl hne => by
      rw [e' _ (by omega)]; exact hdis _ ((hL.2.2.2.2.2.2.2.2.2.2 l hl).2.2.2.2.resolve_left hne).1.1⟩,
    hQ g g' (fun i hi => e' i (by omega)) hq, fun i hi => ?_⟩, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · have hi' : i < rcSize := (show ProverAsm.Statement.Keccak.rcBytes.length = rcSize from rfl) ▸ hi
    obtain ⟨hoff, hown, -⟩ := rc_region h.toBalanceEntry
    have hmap : (m0.dmem.get? (rcAddr + BitVec.ofNat 64 i)).isSome := by rw [(pre_ps h.toBalanceEntry).2.2 i hi]; rfl
    have hret := offStack_not_ret h.toBalanceEntry hoff hi'
    refine (hpost.2.2.2.1 _ fun hc => ?_).trans ((hs1 _ hret).trans (hrc i hi))
    rcases hc with ho | hsc | hg | hu
    · exact entry_not_own hrt1 hmap (hown i hi') ho
    · exact hret (scratch_below h.toBalanceEntry hSr hrsp hsc).1
    · exact hg
    · have := hk0.getRt (hown i hi') hmap; rw [Option.isNone_iff_eq_none.mp hu] at this; cases this
  · show FsAt st2.data.dmem (psOf m0) a.ps.sponge
    obtain ⟨B, hB, hat⟩ := (pre_ps h.toBalanceEntry).1.1
    refine ⟨B, hB, fun i hi => ?_⟩
    have h240 := ProverAsm.Transcript.X64Tier.stateBytes_length hB
    rw [hpk2.2.1 _ (ps240_in (ProverAsm.Transcript.X64Tier.inRange_add _ (by omega))), hat i hi]

/-- **The samples from `check_bus_shape`** (432 to 776): `w`'s block, then seventeen draws, or the exit of its refused
allocation `r`. -/
theorem samples_from432 (hp : Placed code k) {Sr : Nat} (hmal : MallocSpec rt Sr) (hD : DuplexSpec)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) (hSr : Sr + fsz ≤ S)
    (hDS : duplexStack + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 79, g' i = g i) → Q g → Q g') {n : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c432 (P432 rt σ0 m0 a Q n) g st
    (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ c r, Reaches st c ∧ Returned k 436 "malloc" c r ∧ NativeRustcX64.reg r.data .rax = 0 ∧
        Reaches r st' ∧ VecExit st') ∨ ∃ g',
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) cB (PSm rt σ0 m0 a Q n 17) g' st' (rtRel σ0.own)) st :=
  Eventually.bind (malloc432 hp hmal h hS hSr hQ hA) fun r ⟨c, h1, h2, _, hB⟩ =>
    (eventually_reaches (samples_step hp hD h.toBalanceEntry hS hDS hQ hB)).mono fun _ ⟨h3, h4⟩ =>
      h3.imp_left fun h3 => ⟨c, r, h1, h2, h3.1, h4, h3.2⟩

end

end

end ProverAsm.Bus.X64.Balance
