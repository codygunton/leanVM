module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Run
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The cache's insert (x86-64): the entry, the growth, the exit

- `entry_stage` (`0` to `14` or `101`): the pushes, the hash, the test for room.
- `grow_stage` (`101` to `14`): `reserve_rehash`, given its contract `GrowSpec`.
- `start_stage` (`14` to `24`): the probe's registers.
- `exit_stage` (`92`): the exponent's write, the pops, the return, to the contract's post.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hash (add64 sub64 shl4 bucket_end toNat_lt64 blkOf BlkN block_ne enc16 mul_ofNat)
open ProverX64V3Clmul.Execute.SegWalk.Callee.Over (OkAt word_of_write h2At_ones inRange_part)
open ProverX64V3Clmul.Pool.Fixups (load_eval)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.ExecuteFoldInsert (code)

@[expose] public section

/-- `reserve_rehash`'s pool. -/
def growPools : List (Label × List UInt8) := [(".LCPI278_0", List.replicate 16 ctrlDeleted)]

/-- **`reserve_rehash`'s contract** under the run `E` on 16-byte entries, its stops at `Stp`, for at most `B` entries. -/
def GrowSpec [Host] (E : RunCfg) (Stp : MachineState → Prop) (B : Nat) (S : Nat) : Prop :=
  ∀ σ ctrl (t : CT) gm, t.items ≤ B → E.FnOr Stp S (Kraken.label! rehashLabel)
    (fun m ↦ TablePre 16 (bytesE enc16) ProverX64V3Clmul.Hash.hash64 growPools (fun _ ↦ True) E.rt S σ ctrl t gm m ∧
      ProverX64V3Clmul.Hash.TblIn E σ S 16 growPools ctrl t.mask m)
    (fun m m' ↦ TablePost 16 (bytesE enc16) ProverX64V3Clmul.Hash.hash64 1 E.rt S σ ctrl t gm m m' ∧ HoleKept m m')

end

public section

variable [Host] {k : Nat} {E : RunCfg} {S : Nat} {σ0 σ : RtState} {ctrl0 ctrl : BitVec 64} {mask0 : Nat}
  {m0 : MachineData} {key : UInt64} {mp : UInt64 → Option UInt32} {g : CT} {gm : UInt64 → Option (Vector UInt8 8)}

/-- A leaf whose writes are the frame's 48 bytes below the return address. -/
theorem leaf_frame {F a : BitVec 64} {st st' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}
    {S : SState} {l : List Write} (hwf : (cenv F a st rs ro ret).WFRo) (hm : Match (cenv F a st rs ro ret) S st')
    (he : S.mem = l) (hl : ∀ w ∈ l, w.r = 0 ∧ w.off + w.n ≤ 48) :
    Kept st.dmem st'.dmem ∧ SameOutside st.dmem st'.dmem (InRange F 48) := by
  refine ⟨hm.kept_ro hwf, fun p hp ↦ hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp ?_⟩
  obtain ⟨e1, e2⟩ := hl w (he ▸ hw)
  rw [e1] at hb
  have hb' : some (F, 56) = some (b, sz) := hb
  rw [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, -⟩ := hb'
  exact ProverX64V3Clmul.Execute.SegWalk.Callee.Over.inRange_of_le (by omega) (by omega)

omit [Host] in
theorem zero_test {x : BitVec 64} {n : Nat} (h : x = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    CmpOp.apply .eq .W64 x (BitVec.ofNat 64 0) = decide (n = 0) := by
  simp only [CmpOp.apply, low_W64]
  rw [h, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn]

theorem Sta.growthLt (h : Sta E.rt S σ0 ctrl0 mask0 m0 key mp σ ctrl g gm m0) : g.growth < 2 ^ 64 :=
  lt_of_lt_of_le (ProverX64V3Clmul.Pool.Fixups.wordAt_lt h.tbl.tab.growth) (by decide)

/-- **The entry.** -/
theorem entry_stage (hE : E.Ok) (hU : Frd E (frm m0) (reg m0 .rdi)) (hp : Placed code k) (A : Amb E.rt (S + 48) σ0 ctrl0 mask0 m0)
    (h : Sta E.rt S σ0 ctrl0 mask0 m0 key mp σ0 ctrl0 g gm m0) (hsi : reg m0 .rsi = key.toBitVec)
    (hdf : m0.df = false) :
    Eventually E.tr (fun st ↦ ((st.pc = Host.addrOf (k + 101) ∧ g.growth = 0) ∨
        (st.pc = Host.addrOf (k + 14) ∧ 0 < g.growth)) ∧ Regs m0 key st.data ∧ Frm m0 st.data.dmem ∧
      Sta E.rt S σ0 ctrl0 mask0 m0 key mp σ0 ctrl0 g gm st.data) ⟨m0, Host.addrOf k⟩ := by
  have hb := A.base (m := m0) fun _ h ↦ h
  have hwf : (cenv (frm m0) (reg m0 .rdi) m0 [] []).WFRo := cenv_nil hb
  have hmt : Match (cenv (frm m0) (reg m0 .rdi) m0 [] []) entryS m0 :=
    match_c (sizes := []) trivial ⟨by
      show rspOf m0 = rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 48
      rw [show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl, BitVec.sub_add_cancel], by
      show reg m0 .rdi = reg m0 .rdi + BitVec.ofInt 64 0
      rw [ofInt0], trivial⟩ trivial trivial trivial
  have hg : (Sym.load 1 16 8).eval (cenv (frm m0) (reg m0 .rdi) m0 [] []) = BitVec.ofNat 64 g.growth :=
    load_eval h.tbl.tab.growth
  have hz : zRoom.eval (cenv (frm m0) (reg m0 .rdi) m0 [] []) = decide (g.growth = 0) := zero_test hg h.growthLt
  -- what both leaves leave
  have hrest : ∀ {S' st1}, Match (cenv (frm m0) (reg m0 .rdi) m0 [] []) S' st1 →
      OkAt (cenv (frm m0) (reg m0 .rdi) m0 [] []) true 8 [.rbp] []
        [(.rbx, .un .trunc .W32 (.reg .rdx)), (.r12, hashS), (.r14, .reg .rsi)]
        (saves.map fun q ↦ ⟨0, q.1, 8, .reg q.2⟩) S' st1 →
      Regs m0 key st1 ∧ Frm m0 st1.dmem ∧ Sta E.rt S σ0 ctrl0 mask0 m0 key mp σ0 ctrl0 g gm st1 := by
    intro S' st1 hm O
    obtain ⟨hk, hs⟩ := leaf_frame hwf hm O.mem (by decide)
    refine ⟨⟨by rw [O.rsp]; rfl, O.rdi rfl, O.rv (.rbx, .un .trunc .W32 (.reg .rdx)) (by simp), ?_,
      (O.rv (.r14, .reg .rsi) (by simp)).trans hsi, O.ks .rbp (by simp), hm.df.trans hdf⟩, ⟨fun q hq ↦ ?_, fun i hi ↦
        hs _ fun h' ↦ ?_⟩, h.frame A hk hs⟩
    · rw [O.rv (.r12, hashS) (by simp)]
      exact hash_eval hsi
    · have hlt : (reg m0 q.2).toNat < 256 ^ 8 := (reg m0 q.2).isLt
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      all_goals
        refine word_of_write hm (r := 0) (b := frm m0) (sz := 56) rfl (by decide) (v := .reg _) (fun i hi ↦ ?_) rfl hlt
        rw [O.mem]
        simp only [saves, List.map_cons, List.map_nil]
        repeat rw [findWrite_cons, ite_eq_right (by dsimp only; omega)]
        exact findWrite_head hi
    · obtain ⟨h1, h2, h3, h4⟩ := A.nums
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h'
      omega
  refine walk_c hE hp walk_entry hU (st := ⟨m0, Host.addrOf k⟩) .nil hwf (by simp [entryE, AllOf, Stop.RetOk]) (i := 0) rfl hmt
    ⟨fun S' hok st1 hm hc hpc1 ↦ ?_, fun S' hok st1 hm hc hpc1 ↦ ?_, trivial⟩
  · have h0 := hc.1
    simp only at h0
    rw [hz, decide_eq_true_eq] at h0
    exact .done _ ⟨.inl ⟨hpc1, h0⟩, hrest hm (OkAt.of hm hok)⟩
  · have h0 := hc.1
    simp only at h0
    rw [hz, decide_eq_false_iff_not] at h0
    exact .done _ ⟨.inr ⟨hpc1, Nat.pos_of_ne_zero h0⟩, hrest hm (OkAt.of hm hok)⟩

/-- `reserve_rehash`'s precondition at its call, RSP the frame's base. -/
theorem Sta.growPre (A : Amb E.rt (S + 48) σ0 ctrl0 mask0 m0) (hg : g.mask = mask0)
    (h : Sta E.rt S σ0 ctrl0 mask0 m0 key mp σ0 ctrl0 g gm m0)
    (hF : ProverX64V3Clmul.Shim.Callees.FPre E.rt (S + 48) σ0 [(.rdi, 32)] m0)
    (P : PoolOk (S + 48) σ0 ctrl0 mask0 m0 (Kraken.label! ".LCPI278_0").toBitVec (List.replicate 16 ctrlDeleted))
    {m : MachineData} (hm : Sta E.rt S σ0 ctrl0 mask0 m0 key mp σ0 ctrl0 g gm m) (hrsp : rspOf m = frm m0)
    (hrdi : reg m .rdi = reg m0 .rdi) (hdf : m.df = false) :
    TablePre 16 (bytesE enc16) ProverX64V3Clmul.Hash.hash64 growPools (fun _ ↦ True) E.rt S σ0 ctrl0 g gm m := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := disj_facts A.disj
  obtain ⟨n1, n2, n3, n4⟩ := A.nums
  have hst : ∀ {b : BitVec 64} {n' : Nat}, Apart (stackRegion m0 (S + 48)).1 (stackRegion m0 (S + 48)).2 b n' →
      Apart (frm m0 - BitVec.ofNat 64 S) (S + 8) b n' := fun {b n'} h' ↦ by
    have e := ProverAsm.Runtime.X64.FinishGrow.rsp_sub (x := frm m0) (n := S) n2
    simp only [stackRegion] at h'
    unfold Apart at h' ⊢
    omega
  have hst' : ∀ {b : BitVec 64} {n' : Nat}, Apart b n' (stackRegion m0 (S + 48)).1 (stackRegion m0 (S + 48)).2 →
      Apart b n' (frm m0 - BitVec.ofNat 64 S) (S + 8) := fun h' ↦
    ProverX64V3Clmul.Hints.apart_symm (hst (ProverX64V3Clmul.Hints.apart_symm h'))
  have es : stackRegion m S = (frm m0 - BitVec.ofNat 64 S, S + 8) := by unfold stackRegion; rw [hrsp]
  have ep : HashTable.poolRegions growPools = [((Kraken.label! ".LCPI278_0").toBitVec, 16)] := rfl
  have hPb := P.bytes' A hm.mid
  unfold TablePre
  simp only [hrdi]
  refine ⟨(by call_rule hdf), ProverX64V3Clmul.Shim.Callees.rtpre_callee hF (Sf := S) (fsz := 48) le_rfl (by decide) hrsp hm.mid.kept
    hm.mid.inv hm.mid.got, hm.tbl.tab, h.tbl.rep, hg ▸ hm.mid.blk, fun p hp ↦ ?_, ?_, ?_, A.got, trivial⟩
  · obtain rfl := List.mem_singleton.1 hp
    exact ⟨hPb, P.align⟩
  · rw [es, ep, hg]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | hr | rfl
      · exact d1
      · have e := ProverAsm.Runtime.X64.FinishGrow.rsp_sub (x := frm m0) (n := S) n2
        unfold NoWrap
        simp only
        omega
      · exact d3 r hr
      · exact P.nw
    · simp only [List.cons_append, List.pairwise_cons, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, List.pairwise_append.2 ⟨?_, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩⟩
      · rcases hr with rfl | hr | rfl
        · exact hst' d4
        · exact d5 r hr
        · exact P.hdr
      · rcases hr with hr | rfl
        · exact hst (d6 r hr)
        · exact hst P.stk
      · exact (List.pairwise_cons.1 (List.pairwise_cons.1 A.disj.2).2).2
      · obtain rfl := List.mem_singleton.1 hy
        exact P.blk x hx
  · rintro p ⟨r, hr, hx⟩
    rw [ep] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact A.hdrOwn p ⟨_, List.mem_singleton_self _, hx⟩
    · obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Hash.inRange_off hx
      exact P.own i hi

/-- **No room: `reserve_rehash`.** -/
theorem grow_stage {Stp : MachineState → Prop} {B : Nat} (hE : E.Ok) (hF' : E.Full) (hp : Placed code k) (hrh : GrowSpec E Stp B S)
    (hT : TableIn E σ0 (S + 48) 16 cachePools ctrl0 g.mask m0)
    (A : Amb E.rt (S + 48) σ0 ctrl0 g.mask m0) (hB : g.items ≤ B)
    (h : Sta E.rt S σ0 ctrl0 g.mask m0 key mp σ0 ctrl0 g gm m0)
    (hF : ProverX64V3Clmul.Shim.Callees.FPre E.rt (S + 48) σ0 [(.rdi, 32)] m0)
    (P : PoolOk (S + 48) σ0 ctrl0 g.mask m0 (Kraken.label! ".LCPI278_0").toBitVec (List.replicate 16 ctrlDeleted))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 101)) (R : Regs m0 key st.data) (hfr : Frm m0 st.data.dmem)
    (hm : Sta E.rt S σ0 ctrl0 g.mask m0 key mp σ0 ctrl0 g gm st.data) :
    Eventually E.tr (fun st' ↦ (∃ σ' ctrl' g' gm', st'.pc = Host.addrOf (k + 14) ∧ 0 < g'.growth ∧
        g'.mask ≠ 0 ∧ Regs m0 key st'.data ∧ Frm m0 st'.data.dmem ∧
        Sta E.rt S σ0 ctrl0 g.mask m0 key mp σ' ctrl' g' gm' st'.data) ∨ Stp st') st := by
  obtain ⟨n1, n2, n3, n4⟩ := A.nums
  have hU := A.use hE hT
  have hb := A.base hm.mid.kept
  have hwf : (cenv (frm m0) (reg m0 .rdi) st.data [] [] (Host.addrOf (k + 105)).toBitVec).WFRo := cenv_nil hb
  have hmt : Match (cenv (frm m0) (reg m0 .rdi) st.data [] [] (Host.addrOf (k + 105)).toBitVec) hdrS st.data :=
    match_c (sizes := []) trivial (body_ok R.rsp R.rdi) trivial trivial trivial
  refine walk_c hE hp walk_call hU .nil hwf (by simp [callE, AllOf, Stop.RetOk]) hpc hmt ⟨fun S' hok st2 hm2 _ hpc2 ↦ ?_, trivial⟩
  have O := OkAt.of hm2 hok
  obtain ⟨hk, hs⟩ := leaf_frame hwf hm2 O.mem (by decide)
  have h2 := hm.frame A hk hs
  have hfr2 : Frm m0 st2.data.dmem := by
    -- only the callee's return address is written
    refine hfr.frame (W := InRange (frm m0) 8) (fun p hp ↦ hm2.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb', h1, h2⟩ ↦ hp ?_)
      fun i h8 hi h' ↦ ?_
    · rw [O.mem, List.mem_singleton] at hw
      subst hw
      have hb'' : some (frm m0, 56) = some (b, sz) := hb'
      rw [Option.some.injEq, Prod.mk.injEq] at hb''
      obtain ⟨rfl, -⟩ := hb''
      dsimp only at h1 h2
      exact ProverX64V3Clmul.Execute.SegWalk.Callee.Over.inRange_of_le (by omega) (by omega)
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h'
      omega
  have hrsp2 : rspOf st2.data = frm m0 := by
    rw [O.rsp]; exact ofInt0 _
  have hrdi2 : reg st2.data .rdi = reg m0 .rdi := (O.rv (.rdi, .ptr 1 0) (by simp)).trans (ofInt0 _)
  have hr152 : reg st2.data .r15 = reg m0 .rdi := (O.rv (.r15, .ptr 1 0) (by simp)).trans (ofInt0 _)
  have k2 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14], reg st2.data r = reg st.data r := O.ks
  have hdf2 : st2.data.df = false := hm2.df.trans R.df
  clear hok O
  obtain ⟨hpcl, hret⟩ := hpc2
  have hpre := h.growPre A rfl hF P h2 hrsp2 hrdi2 hdf2
  have e2 : st2 = ⟨st2.data, Kraken.label! rehashLabel⟩ := by rw [← hpcl]
  rw [e2]
  refine (hrh σ0 ctrl0 g gm hB st2.data ⟨⟨hpre, ⟨by rw [hrdi2]; exact hT.hdr, fun d q ⟨r, hr, hq⟩ ↦ by
      obtain rfl := List.mem_singleton.1 hr
      exact hT.pools d q ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq⟩, by
      rw [hrdi2]
      refine ProverAsm.Runtime.Thaw.call hT.thaw h2.mid.out fun q hq ↦ ?_
      rcases hq with h | h | h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch at h ⊢
        have e := ProverAsm.Runtime.X64.FinishGrow.rsp_sub (x := frm m0) (n := S) n2
        rw [hrsp2, inRange_iff (by omega)] at h
        rw [inRange_iff (by omega)]
        omega
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (ProverX64V3Clmul.Hash.unm_of_kept h2.mid.kept h)))⟩⟩, fun q hq ↦ hT.stk q (by
      unfold scratchRet at hq ⊢
      have e := ProverAsm.Runtime.X64.FinishGrow.rsp_sub (x := frm m0) (n := S) n2
      rw [hrsp2, inRange_iff (by omega)] at hq
      rw [inRange_iff (by omega)]
      omega)⟩).bindR fun st3 h3 ↦ ?_
  rcases h3 with ⟨hpc3, hrsp3, hpost, hhole⟩ | h3
  swap
  · exact .done _ (.inr h3)
  have hpost' := hpost
  unfold TablePost at hpost'
  simp only [hrdi2] at hpost'
  obtain ⟨hdf3, s3, _, _, hrt3, -⟩ := hpost'
  obtain ⟨σ', ctrl', g', hM, h0', hgr, htab, hrep⟩ := h2.mid.rehash hF' A hrdi2 (fun p hp' ↦ by
    unfold scratch at hp' ⊢
    have e := ProverAsm.Runtime.X64.FinishGrow.rsp_sub (x := frm m0) (n := S) n2
    rw [hrsp2, inRange_iff (by omega)] at hp'
    rw [inRange_iff (by omega)]
    omega) hpost hhole
  have k3 : ∀ r, calleeSaved r = true → reg st3.data r = reg st2.data r := hrt3.1.1
  have hfr3 : Frm m0 st3.data.dmem := by
    refine hfr2.frame hrt3.2.2.2.1 fun i h8 hi hw ↦ ?_
    have hin : InRange (frm m0) 56 (frm m0 + BitVec.ofNat 64 i) := ProverX64V3Clmul.Hints.inRange_off0 hi
    obtain ⟨g1, g2, g3, g4⟩ := A.stk (A.frame_ret hin)
    rcases hw with h' | h' | (h' | h') | h'
    · exact g2 h'
    · unfold scratch at h'
      have e := ProverAsm.Runtime.X64.FinishGrow.rsp_sub (x := frm m0) (n := S) n2
      rw [hrsp2, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h'
      omega
    · exact g3 h'
    · exact g4 h'
    · have := h2.mid.kept _ g1
      rw [Option.isNone_iff_eq_none.1 h'] at this
      cases this
  have h3 : Sta E.rt S σ0 ctrl0 g.mask m0 key mp σ' ctrl' g' gm st3.data := ⟨hM, htab, hrep, h2.tbl.rel⟩
  have hpc3' : st3.pc = Host.addrOf (k + 105) := hpc3.trans hret
  have hrsp3' : rspOf st3.data = frm m0 + 8#64 := by rw [hrsp3, hrsp2]
  have hr153 : reg st3.data .r15 = reg m0 .rdi := (k3 _ rfl).trans hr152
  have hb3 := A.base hM.kept
  have hwf3 : (cenv (frm m0) (reg m0 .rdi) st3.data [] []).WFRo := cenv_nil hb3
  have hmt3 : Match (cenv (frm m0) (reg m0 .rdi) st3.data [] []) backS st3.data :=
    match_c (sizes := []) trivial ⟨by show rspOf st3.data = frm m0 + BitVec.ofInt 64 8; rw [hrsp3']; rfl,
      by show reg st3.data .r15 = reg m0 .rdi + BitVec.ofInt 64 0; rw [hr153, ofInt0], trivial⟩ trivial trivial trivial
  refine walk_c hE hp walk_back hU .nil hwf3 (by simp [backE, AllOf, Stop.RetOk]) hpc3' hmt3
    ⟨fun S' hok st4 hm4 _ hpc4 ↦ ?_, trivial⟩
  have O := OkAt.of hm4 hok
  obtain ⟨hk4, hs4⟩ := leaf_frame hwf3 hm4 O.mem (by decide)
  have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq_ro hwf3 O.mem
  have k4 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14], reg st4.data r = reg st.data r := fun r hr ↦
    (O.ks r hr).trans ((k3 r (by revert r; decide)).trans (k2 r hr))
  exact .done _ (.inl ⟨σ', ctrl', g', gm, hpc4, hgr, h0', ⟨by rw [O.rsp]; rfl, O.rdi rfl,
    (k4 _ (by simp)).trans R.rbx, by rw [k4 _ (by simp)]; exact R.r12, (k4 _ (by simp)).trans R.r14,
    (k4 _ (by simp)).trans R.rbp, hm4.df.trans hdf3⟩, hd4 ▸ hfr3, h3.frame A hk4 hs4⟩)

/-- **The probe's start.** -/
theorem start_stage (hE : E.Ok) (hp : Placed code k) {c : Cx (Vector UInt8 8)} {d : DataMem} (T : Tab E c d) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 14)) (hd : st.data.dmem = d) (hrsp : rspOf st.data = c.F + 8#64)
    (hrdi : reg st.data .rdi = c.a) (h12 : (reg st.data .r12).toNat = c.h) (h14 : reg st.data .r14 = c.key.toBitVec)
    (hbx : reg st.data .rbx = c.rbx) (hbp : reg st.data .rbp = c.rbp) (hdf : st.data.df = false)
    (w0 : WordAt d (c.a + BitVec.ofNat 64 0) 8 c.ctrl.toNat) (w8 : WordAt d (c.a + BitVec.ofNat 64 8) 8 c.t.mask) :
    Eventually E.tr (Loop k c d 0) st := by
  have hwf : (cenv c.F c.a st.data [] []).WFRo := cenv_nil (hd ▸ T.base)
  have hmt : Match (cenv c.F c.a st.data [] []) hdrS st.data :=
    match_c (sizes := []) trivial (body_ok hrsp hrdi) trivial trivial trivial
  refine walk_c hE hp walk_start T.use .nil hwf (by simp [startE, AllOf, Stop.RetOk]) hpc hmt ⟨fun S' hok st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hok
  have hax : reg st1.data .rax = c.ctrl := by
    rw [O.rv (.rax, .load 1 0 8) (by simp), load_eval (v := c.ctrl.toNat) (by
      show WordAt st.data.dmem (c.a + BitVec.ofNat 64 0) 8 _; rw [hd]; exact w0), ofNat_toNat]
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 c.t.mask := by
    rw [O.rv (.rdx, .load 1 8 8) (by simp), load_eval (v := c.t.mask) (by
      show WordAt st.data.dmem (c.a + BitVec.ofNat 64 8) 8 _; rw [hd]; exact w8)]
  have h12' : reg st1.data .r12 = reg st.data .r12 := O.ks .r12 (by simp)
  refine .done _ ⟨hpc1, ⟨(hm1.dmem_eq_ro hwf O.mem).trans hd, by rw [O.rsp]; rfl, O.rdi rfl, hax, hdx, ?_,
    (O.ks .r14 (by simp)).trans h14, (O.ks .rbx (by simp)).trans hbx, (O.ks .rbp (by simp)).trans hbp, hm1.df.trans hdf⟩,
    ⟨h2At_h2L h12 (O.vr (.mm0, h2L) (by simp)), h2At_ones (O.vr (.mm1, _) (List.mem_cons_of_mem _ (List.mem_singleton_self _)))⟩,
    .inl ⟨O.rv (.r9, .lit 0) (by simp), SlotSt.init⟩,
    ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩, ?_, ?_⟩
  · rw [O.rv (.rcx, h2S) (by simp)]
    exact h2_eval h12
  · rw [h12', h12]
    rfl
  · rw [O.rv (.r8, .lit 0) (by simp)]
    rfl

/-- **The exit**: the exponent written at the key's bucket, the registers restored, the return. -/
theorem exit_stage (hE : E.Ok) (hp : Placed code k) {t0 : RawTable UInt64 UInt32} (A : Amb E.rt (S + 48) σ0 ctrl0 t0.mask m0)
    (hT : TableIn E σ0 (S + 48) 16 cachePools ctrl0 t0.mask m0)
    {st : MachineState} (h : Sta E.rt S σ0 ctrl0 t0.mask m0 key mp σ ctrl g gm st.data) (hfr : Frm m0 st.data.dmem)
    (hpc : st.pc = Host.addrOf (k + 92)) (hrsp : rspOf st.data = frm m0 + 8#64) (hrdi : reg st.data .rdi = reg m0 .rdi)
    (hrax : reg st.data .rax = ctrl) (hrbx : reg st.data .rbx = UnOp.apply .trunc .W32 (reg m0 .rdx))
    (hrbp : reg st.data .rbp = reg m0 .rbp) (hdf : st.data.df = false) {I : Nat}
    (h11 : reg st.data .r11 = - BitVec.ofNat 64 I) (hI : I ≤ g.mask) (hf : g.Full I) (hkI : g.key I = key) :
    Eventually E.tr (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      TablePost 16 (bytesE enc64) foldHash64 0 E.rt (S + 48) σ0 ctrl0 t0
        (fun k ↦ if k = key then some (UInt32.ofBitVec ((reg m0 .rdx).setWidth 32)) else mp k) m0 st'.data ∧
      HoleKept m0 st'.data) st := by
  have hU := A.use hE hT
  have h0 := h.full_ne hI hf
  have hN := h.blkN h0
  have hb := A.base h.mid.kept
  have hreg := h.regs A (blkOf 16 ctrl g.mask) (by rw [regions_ne h0]; exact List.mem_singleton_self _)
  have eB : bucketAt ctrl 16 I + BitVec.ofNat 64 8 =
      (blkOf 16 ctrl g.mask).1 + BitVec.ofNat 64 (16 * (g.mask - I) + 8) := by
    have e : bucketAt ctrl 16 I = (blkOf 16 ctrl g.mask).1 + BitVec.ofNat 64 (16 * (g.mask - I)) := by
      show ctrl - BitVec.ofNat 64 (16 * (I + 1)) = ctrl - BitVec.ofNat 64 (16 * (g.mask + 1)) + _
      rw [show 16 * (g.mask + 1) = 16 * (I + 1) + 16 * (g.mask - I) by omega, BitVec.ofNat_add, ← BitVec.sub_sub,
        BitVec.sub_add_cancel]
    rw [e, addr_add]
  have hoff : COff (frm m0) (reg m0 .rdi) st.data.dmem (bucketAt ctrl 16 I + BitVec.ofNat 64 8) 4 := by
    rw [eB]; exact hreg.sub (by unfold blkOf; simp only; omega) (by decide)
  have eI : BitVec.ofNat 64 16 * BitVec.ofNat 64 I = BitVec.ofNat 64 (16 * I) := by
    rw [mul_ofNat, toNat_lt64 (Nat.lt_of_le_of_lt hI h.maskLt)]
  have hwf : (cenv (frm m0) (reg m0 .rdi) st.data [(bucketAt ctrl 16 I + BitVec.ofNat 64 8, 4)] []).WFRo :=
    cenv_one hb hoff
  have hmt : Match (cenv (frm m0) (reg m0 .rdi) st.data [(bucketAt ctrl 16 I + BitVec.ofNat 64 8, 4)] []) valS st.data :=
    match_c (sizes := [4]) ⟨rfl, trivial⟩ (body_ok hrsp hrdi) trivial trivial
      ⟨by
        show (mkAdd64 (.reg .rax) (mkBin .shl .W64 (.reg .r11) (.lit 4))).eval _ = Env.base _ 2 + BitVec.ofInt 64 8
        rw [eval_mkAdd64, eval_mkBin, cenv_base (r := 0) rfl]
        show reg st.data .rax + BinOp.apply .shl .W64 (reg st.data .r11) (BitVec.ofNat 64 4) = _
        rw [hrax, h11, shl4, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
          show BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = BitVec.ofNat 64 16 from rfl, ← bucket_end, ← eI]
        ring, trivial⟩
  refine walk_c hE hp walk_exit hU (.own fun i hi ↦ h.blkAcc hE hT h0 (by
      rw [eB, addr_add]; exact ProverX64V3Clmul.Hash.inRange_add _ (by unfold blkOf; simp only; omega))) hwf (by simp [exitE, AllOf, Stop.RetOk]) hpc hmt ⟨fun S' hok st1 hm _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm hok
  have hr2 : (cenv (frm m0) (reg m0 .rdi) st.data [(bucketAt ctrl 16 I + BitVec.ofNat 64 8, 4)] []).regions[2]? =
      some (bucketAt ctrl 16 I + BitVec.ofNat 64 8, 4) := rfl
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hwf
  have hs : SameOutside st.data.dmem st1.data.dmem (InRange (bucketAt ctrl 16 I + BitVec.ofNat 64 8) 4) := by
    refine fun p hp' ↦ hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb', h1, h2⟩ ↦ hp' ?_
    rw [O.mem, List.mem_singleton] at hw
    subst hw
    rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, -⟩ := hb'
    dsimp only at h1 h2
    exact ProverX64V3Clmul.Execute.SegWalk.Callee.Over.inRange_of_le (by omega) (by omega)
  have hld : ∀ {o v}, WordAt st.data.dmem (frm m0 + BitVec.ofNat 64 o) 8 v → (Sym.load 0 o 8).eval
      (cenv (frm m0) (reg m0 .rdi) st.data [(bucketAt ctrl 16 I + BitVec.ofNat 64 8, 4)] []) = BitVec.ofNat 64 v :=
    fun h ↦ load_eval h
  have hrsp0 : rspOf m0 = frm m0 + BitVec.ofNat 64 48 := by unfold frm; rw [BitVec.sub_add_cancel]
  have hvx : (UInt32.ofBitVec ((reg m0 .rdx).setWidth 32)).toNat = (reg m0 .rdx).toNat % 2 ^ 32 :=
    BitVec.toNat_setWidth _ _
  refine .done _ ⟨?_, ?_, h.put A hI hf hkI hk hs (fun j hj ↦ ?_) (hm.df.trans hdf) fun r hr ↦ ?_⟩
  · -- the entry's return address
    have hmap : ∀ i < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) =
        some ((st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 i)).getD 0) := fun i hi ↦ by
      have := hb.frame (48 + i) (by omega)
      rw [hrsp0, addr_add]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 this
      rw [hy]; rfl
    have hra : ∀ i < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) =
        m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [hrsp0, addr_add]; exact hfr.2 i hi
    have h1 : st1.pc = Int64.ofBitVec ((cenv (frm m0) (reg m0 .rdi) st.data
      [(bucketAt ctrl 16 I + BitVec.ofNat 64 8, 4)] []).load 0 48 8) := hpc1
    rw [h1, retOf, ← loadInt_congr hra, loadInt_of_get? _ _ 8 _ hmap, Option.getD_some]
    unfold Env.load
    simp only [cenv_base0]
    congr 3
    refine List.map_congr_left fun i hi ↦ ?_
    rw [hrsp0, addr_add]
    rfl
  · rw [O.rsp, hrsp0, BitVec.add_assoc]; rfl
  · have := hm.mem 2 _ 4 hr2 j hj
    rw [addr_add] at this
    rw [this]
    unfold memByte
    rw [O.mem, show j = 0 + j from (Nat.zero_add j).symm, findWrite_head hj]
    refine congrArg some ?_
    show Sym.byteOf (UnOp.apply .trunc .W32 (reg st.data .rbx)) j = _
    rw [hrbx, hvx, Nat.zero_add]
    simp only [Sym.byteOf, UnOp.apply, toNat_ext, toNat_low, Width.bits, Nat.mod_mod]
    refine UInt8.toNat_inj.1 ?_
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> norm_num
  · by_cases hbp : r = .rbp
    · subst hbp
      exact (O.ks .rbp (by simp)).trans hrbp
    · have hq : ∃ o, (o, r) ∈ saves := by
        revert hr hbp; cases r <;> simp [saves, calleeSaved]
      obtain ⟨o, hq⟩ := hq
      rw [O.rv (r, .load 0 o 8) (List.mem_map.2 ⟨_, hq, rfl⟩), hld (hfr.1 _ hq), ofNat_toNat]

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert
