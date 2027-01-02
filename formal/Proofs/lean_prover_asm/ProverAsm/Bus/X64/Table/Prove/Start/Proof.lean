module

public import ProverAsm.Bus.X64.Table.Prove.Step
public import ProverAsm.Bus.X64.BodyKit.Enter
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Table.Prove.Start.Walks
import all ProverAsm.Bus.X64.Table.Prove.Start.Walks
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# The head of `table_sumcheck::prove` (0 to 84)

`head`: from the entry to the head of the loop that builds the tables, with no table built, or the allocation of the tables' buffer was refused. The number of rounds is the greatest of the six heights.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverX64V3Clmul.Bus.TableSumcheckProve (jumpTargets)

set_option Elab.async false

section
variable [Host] {c : TCall} {k : Nat} {R : MachineState → Prop}

/-- **The frame is made** (0 to 10). -/
theorem start (he : Entry c) (H : HomeC c) (hp : Placed tableCode k)
    (cont : ∀ st1, st1.pc = Host.addrOf (k + 10) → KeptC c (depth c.m0) c.σ c.sc.lines c.a.ps.proofBlock st1.data → reg st1.data .rbp = rspOf c.m0 - 8#64 →
      SameOutside c.m0.dmem st1.data.dmem (scratch c.m0 c.S) → (∀ r ∈ [Reg64.rsi, .r8, .rcx, .rdx, .rdi], reg st1.data r = reg c.m0 r) → Reaches ⟨c.m0, Host.addrOf (k + 0)⟩ st1 → Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R ⟨c.m0, Host.addrOf (k + 0)⟩ := by
  have h1 := H.rsp
  have h2 : 3840 + 112 ≤ c.S := H.room
  have h48 : (rspOf c.m0 - 48#64).toNat = (rspOf c.m0).toNat - 48 := H.sub (n := 48) (by omega)
  let gs : Nat → BitVec 64 := fun j ↦ if j = 17 then rspOf c.m0 - 48#64 else
    [reg c.m0 .rbp, reg c.m0 .r15, reg c.m0 .r14, reg c.m0 .r13, reg c.m0 .r12, reg c.m0 .rbx, reg c.m0 .rsi, reg c.m0 .r8, reg c.m0 .rcx, reg c.m0 .rdx, reg c.m0 .rdi].getD (j - 18) 0
  have hnw : NoWrap (rspOf c.m0 - 48#64) 56 := by unfold NoWrap; omega
  have hret : ∀ q, InRange (rspOf c.m0 - 48#64) 56 q → scratchRet c.m0 c.S q := fun q hq ↦ H.stkR.mpr (by have := (inRange_iff hnw).mp hq; omega)
  have hwf : (pushT.envAt k gs c.m0).WFRo := wf_of (fun r hr ↦ by
    rw [List.mem_singleton.mp (show r ∈ [(rspOf c.m0 - 48#64, 56)] from hr)]
    exact ⟨fun i hi ↦ mapped_in H.rt.1.2.2 (hret _ (inRange_lt' hi)), hnw⟩) (List.pairwise_singleton _ _)
  have e8 : ∀ i ≤ 48, rspOf c.m0 - 48#64 + BitVec.ofNat 64 i = rspOf c.m0 - BitVec.ofNat 64 (48 - i) := fun i hi ↦ by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), h48, H.sub (by omega)]
    omega
  refine walk_step (st := ⟨c.m0, Host.addrOf (k + 0)⟩) hp wPush rfl hwf (Cut2.match_of (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h))
    ⟨trivial, trivial⟩ (Reaches.refl _) ⟨fun st1 hl hr1 ↦ ?_, trivial⟩
  · simp only [pushT, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf c.m0 = rspOf c.m0 - 48#64 + BitVec.ofNat 64 48
      rw [e8 48 le_rfl]
      exact (BitVec.sub_zero _).symm
    all_goals rfl
  have hreg := fun r v (h : wPush.S0.reg r = some v) ↦ hl.1.regs r v h
  have hso := hl.1.sameOutside_within hwf (show writesWithin wPush.S0 [(0, 0, 48)] = true by decide +kernel)
  have hs : SameOutside c.m0.dmem st1.data.dmem (scratch c.m0 c.S) := fun q hq ↦ hso q fun ⟨p, hp', b, n, hb, h3, h4⟩ ↦ hq (by
    rw [List.mem_singleton.mp hp'] at hb h3 h4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (rspOf c.m0 - 48#64, 56) = some (b, n) from hb))
    rw [h48] at h3 h4
    exact H.stk.mpr (by simp only at h3 h4; omega))
  have hword : ∀ {o : Nat} {v : Sym}, hasWord pushT wPush.S0 0 o v = true → WordAt st1.data.dmem (rspOf c.m0 - 48#64 + BitVec.ofNat 64 o) 8 (v.eval (pushT.envAt k gs c.m0)).toNat := fun h ↦
    leaf_word hl.1 h (show (pushT.regions gs)[0]? = some (rspOf c.m0 - 48#64, 56) from rfl)
  have hsp : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 (depth c.m0) := by
    rw [← H.gf0]
    refine (hreg .rsp _ rfl).trans ?_
    show BinOp.sub.apply .W64 (BinOp.and.apply .W64 (rspOf c.m0 - 48#64 + BitVec.ofInt 64 0) (BitVec.ofNat 64 18446744073709551552)) (BitVec.ofNat 64 3840) = _
    rw [sub64, and64, add_ofInt_zero]
    unfold gf areaAt
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    congr 1
  have hsv : Saved (rbpSlots c.m0) c.m0 st1.data.dmem := fun r hr ↦ by
    simp only [rbpSlots, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (e8 0 (by decide)) ▸ hword (o := 0) (v := .var 23) (by decide +kernel)
    · exact (e8 8 (by decide)) ▸ hword (o := 8) (v := .var 22) (by decide +kernel)
    · exact (e8 16 (by decide)) ▸ hword (o := 16) (v := .var 21) (by decide +kernel)
    · exact (e8 24 (by decide)) ▸ hword (o := 24) (v := .var 20) (by decide +kernel)
    · exact (e8 32 (by decide)) ▸ hword (o := 32) (v := .var 19) (by decide +kernel)
    · exact (e8 40 (by decide)) ▸ hword (o := 40) (v := .var 18) (by decide +kernel)
  have hk := H.enter hsp (hl.1.df.trans he.pre.1) hsv (hl.1.kept_ro hwf) hs (VecHdr.block_nodup _)
  refine cont st1 hl.2.2 hk ((hreg .rbp _ rfl).trans (e8 40 (by decide))) hs (fun r hr ↦ ?_) hr1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  exacts [hreg .rsi _ rfl, hreg .r8 _ rfl, hreg .rcx _ rfl, hreg .rdx _ rfl, hreg .rdi _ rfl]

/-! ## The greatest height -/

/-- The code's greater of `x` and `y`, by `cmovbe`. -/
def mxS (x y : Sym) : Sym := .ite (.or (.cmp .ult .W64 x y) (.cmp .eq .W64 x y)) y x

/-- The greatest of the six heights, as the code has it: the first step is by `cmova`. -/
def maxS : Sym := mxS (mxS (mxS (mxS (.ite (.and (.not (.cmp .ult .W64 (.var 25) (.var 26))) (.not (.cmp .eq .W64 (.var 25) (.var 26)))) (.var 25) (.var 26)) (.var 27)) (.var 28)) (.var 29)) (.var 30)

theorem mxS_eval {env : Env} {x y : Sym} : ((mxS x y).eval env).toNat = max (x.eval env).toNat (y.eval env).toNat := by
  show (if (CmpOp.ult.apply .W64 (x.eval env) (y.eval env) || CmpOp.eq.apply .W64 (x.eval env) (y.eval env)) = true then y.eval env else x.eval env).toNat = _
  rw [ult64, eq64]
  split
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · omega
    · rw [h, Nat.max_self]
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
    omega

theorem maxS_eval {env : Env} : (maxS.eval env).toNat = max (max (max (max (max (env.vars 25).toNat (env.vars 26).toNat) (env.vars 27).toNat) (env.vars 28).toNat) (env.vars 29).toNat) (env.vars 30).toNat := by
  unfold maxS
  rw [mxS_eval, mxS_eval, mxS_eval, mxS_eval]
  have h : ((Sym.ite (.and (.not (.cmp .ult .W64 (.var 25) (.var 26))) (.not (.cmp .eq .W64 (.var 25) (.var 26)))) (.var 25) (.var 26)).eval env).toNat = max (env.vars 25).toNat (env.vars 26).toNat := by
    show (if (!CmpOp.ult.apply .W64 (env.vars 25) (env.vars 26) && !CmpOp.eq.apply .W64 (env.vars 25) (env.vars 26)) = true then env.vars 25 else env.vars 26).toNat = _
    rw [ult64, eq64]
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      omega
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_and_or, not_not] at h
      rcases h with h | h
      · omega
      · rw [h, Nat.max_self]
  rw [h]
  rfl

omit [Host] in
/-- The greatest height of six tables. -/
theorem n_eq {a : TableArgs} (h : a.ts.length = 6) :
    a.n = max (max (max (max (max (a.ts.getD 0 default).tau (a.ts.getD 1 default).tau) (a.ts.getD 2 default).tau) (a.ts.getD 3 default).tau) (a.ts.getD 4 default).tau) (a.ts.getD 5 default).tau := by
  unfold TableArgs.n
  match hts : a.ts, h with
  | [t0, t1, t2, t3, t4, t5], _ => simp [List.foldl]

end

/-- **The head of `table_sumcheck::prove`**: from its entry to the head of the loop that builds the tables. -/
public theorem head [Host] {c : TCall} {k Sr : Nat} (he : Entry c) (hp : Placed tableCode k) (hmal : MallocSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 0 (· = c.m0) (At k 84 fun m ↦ ∃ σ' P pv, FormCut c 0 σ' c.sc.lines P pv m) := by
  rintro _ rfl
  have H : HomeC c := he.home (by omega)
  have hpre := he.pre
  obtain ⟨-, -, -, -, -, h6, hb6, hin, -, -, hcx, -, -, -⟩ := hpre
  refine start he H hp fun st1 hpc1 k1 b1 s1 r1 hr1 ↦ ?_
  have hpv : c.a.ps.proofBlock = [] ++ c.a.ps.heap.proof.block 1 := rfl
  -- The six heights.
  have hin1 : (reg c.m0 .rsi, 6 * tableInputBytes) ∈ inputs c ++ consts := List.mem_append_left _ (List.mem_append_left _ (.head _))
  obtain ⟨sin, qin⟩ := he.ro_seen H k1 hin1 (show 0 < 576 by decide)
  have tau : ∀ i < 6, ByteWord st1.data.dmem (reg c.m0 .rsi + BitVec.ofNat 64 (96 * i + 88)) 8 (BitVec.ofNat 64 (c.a.ts.getD i default).tau) := fun i hi ↦ by
    have h := ProverAsm.Bus.X64.wordAt_of_usizeAt (hin i hi).2.2.2.2
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at h
    refine .ofNat (h.of_agree fun j hj ↦ ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact qin _ (inRange_lt' (by show _ < 6 * 96; have : tableInputBytes * i = 96 * i := rfl; omega))
  have hsy : "malloc" ∈ runtimeSyms := by decide +kernel
  let vs : List (BitVec 64) := [reg c.m0 .rsi, gotAddr "malloc", reg c.m0 .r8, reg c.m0 .rcx, reg c.m0 .rdx, reg c.m0 .rdi] ++ (List.range 6).map fun i ↦ BitVec.ofNat 64 (c.a.ts.getD i default).tau
  have hrs : headT.regions (gh c vs) = frameReg c.m0 :: [(reg c.m0 .rsi, 576), (gotAddr "malloc", 8)] := rfl
  have bi : (headT.envAt k (gh c vs) st1.data).base 1 = reg c.m0 .rsi := rfl
  refine table_walk H k1 b1 hp wHead hrs ⟨sin, got_seen H k1 hsy, trivial⟩ ⟨⟨.inl rfl, trivial⟩, trivial, trivial⟩ hpc1 rfl
    ⟨(r1 _ (by simp)).trans (add_ofInt_zero _).symm, r1 _ (by simp), r1 _ (by simp), r1 _ (by simp), r1 _ (by simp), trivial⟩
    ⟨tau 0 (by decide), tau 1 (by decide), tau 2 (by decide), tau 3 (by decide), tau 4 (by decide), tau 5 (by decide), ?_, trivial⟩ ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨rfl, trivial⟩ hr1
    ⟨⟨0, [(632, 640), (1936, 1944), (1760, 1768), (1712, 1720), (672, 680)], depth c.m0 + 8, by decide +kernel, by omega, fun st2 hl2 hr2 k2 s2 ↦ ?_⟩, trivial⟩
  · show ByteWord st1.data.dmem (gotAddr "malloc" + BitVec.ofNat 64 0) 8 (Kraken.Labels.label! "malloc").toBitVec
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact got_label k1 hsy
  have tw := fun {o v} (hx : hasWord headT wHead.S0 0 (o + 8) v = true) ↦ tmpl_word H hrs hl2 (o := o) (v := v) hx
  have hn : FW c st2.data 632 c.a.n := by
    have h := tw (o := 632) (v := maxS) (by decide +kernel)
    rw [maxS_eval] at h
    have ht : ∀ i < 6, (BitVec.ofNat 64 (c.a.ts.getD i default).tau).toNat = (c.a.ts.getD i default).tau := fun i hi ↦ ofNat_word (hin i hi).2.2.2.2.1
    rw [show c.a.n = _ from n_eq h6, ← ht 0 (by decide), ← ht 1 (by decide), ← ht 2 (by decide), ← ht 3 (by decide), ← ht 4 (by decide), ← ht 5 (by decide)]
    exact h
  have hout : FW c st2.data 1936 (reg c.m0 .rdi).toNat := tw (v := .var 24) (by decide +kernel)
  have hinp : FW c st2.data 1760 (reg c.m0 .rsi).toNat := by
    have h := tw (o := 1760) (v := .ptr 1 0) (by decide +kernel)
    rwa [show (Sym.ptr 1 0).eval (headT.envAt k (gh c vs) st1.data) = reg c.m0 .rsi from add_ofInt_zero _] at h
  have hzp : FW c st2.data 1712 (reg c.m0 .rdx).toNat := tw (v := .var 23) (by decide +kernel)
  have hzl : FW c st2.data 672 c.a.zeta.length := by rw [← hcx]; exact tw (v := .var 22) (by decide +kernel)
  have h14 : reg st2.data .r14 = reg c.m0 .r8 := tmpl_reg hl2 (show wHead.S0.reg .r14 = some (.var 21) by decide +kernel)
  have hdi : (reg st2.data .rdi).toNat = 1344 := congrArg BitVec.toNat (tmpl_reg hl2 (show wHead.S0.reg .rdi = some (.lit 1344) by decide +kernel))
  -- The transcript is as at the entry.
  have hT2 : TranscriptIn c.σ st2.data.dmem (reg c.m0 .r8) c.a.ps c.a.ps.sponge [] c.a.ps.heap.proof := by
    have h := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h0 : TranscriptIn c.σ c.m0.dmem (reg c.m0 .r8) c.a.ps c.a.ps.sponge [] c.a.ps.heap.proof := ⟨h.2.1, by rw [List.append_nil]; exact h.1⟩
    have h1 := h0.keep (d' := st1.data.dmem) (σ' := c.σ) (fun q hq ↦ s1 q fun hx ↦ H.stk_blocks (stk_ret H hx) ?_) (ProverAsm.Transcript.X64Tier.ProverStateAt.live h0.2)
    · exact s2.transcript he H h1 k2 fun b hb ↦ ⟨hb, hb⟩
    · obtain ⟨r, hr, hq⟩ := hq
      refine ⟨r, ?_, hq⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_left _ (psIn c).state
      · unfold TranscriptTier.PsHeap.blocks at hr
        rw [List.append_assoc] at hr
        exact (List.mem_append.mp hr).elim (List.mem_append_right _) fun hr ↦ List.mem_append_left _ ((psIn c).opens r hr)
  refine malloc_step H hmal hSr k2 hl2.2.2.1 hdi (by decide) hr2 fun st3 σ3 own3 hown k3 a3 ↦ ?_
  have hpc3 : st3.pc = Host.addrOf (k + 34) := a3.pc.trans hl2.2.2.2
  have s3 : Stay c [] c.a.ps.proofBlock st2.data st3.data := .after a3
  have cs := fun {l : Label} {v : BitVec 64} (h : constWord l 0 v = true) ↦ he.const H k3 h
  obtain ⟨w1, n1, l1, m1⟩ := cs (l := ".LCPI336_1") (v := BitVec.ofNat 64 4) (by decide +kernel)
  obtain ⟨w2, n2, l2, m2⟩ := cs (l := ".LCPI336_2") (v := BitVec.ofNat 64 (2 ^ 63)) (by decide +kernel)
  obtain ⟨w3, n3, l3, m3⟩ := cs (l := ".LCPI336_3") (v := BitVec.ofNat 64 8) (by decide +kernel)
  let vs3 : List (BitVec 64) := [addrOf ".LCPI336_1", addrOf ".LCPI336_2", addrOf ".LCPI336_3", reg c.m0 .r8, reg st3.data .rax]
  have hrs3 : bufT.regions (gh c vs3) = frameReg c.m0 :: [(addrOf ".LCPI336_1", 8), (addrOf ".LCPI336_2", 8), (addrOf ".LCPI336_3", 8)] := rfl
  refine table_walk H k3 (s3.rbp.trans (s2.rbp.trans b1)) hp wBuf hrs3 ⟨he.const_seen H k3 m1 l1 (by decide), he.const_seen H k3 m2 l2 (by decide), he.const_seen H k3 m3 l3 (by decide), trivial⟩
    ⟨⟨.inl rfl, .inl rfl, trivial⟩, ⟨.inl rfl, trivial⟩, trivial, trivial⟩ hpc3 rfl ⟨(a3.regs .r14 rfl).trans h14, rfl, trivial⟩ ⟨w1, w2, w3, trivial⟩ ⟨rfl, rfl, rfl, trivial⟩ trivial (fun _ h ↦ by cases h)
    (bs := [(896, 32), (1024, 32), (1440, 32)]) rfl (by decide) ⟨rfl, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st4 hl4 hr4 k4 s4 ↦ .done _ (.inr ?_)⟩,
      ⟨8, [(1064, 1088), (896, 928), (1024, 1056), (1440, 1472), (440, 448), (1728, 1736)], depth c.m0, by decide +kernel, by omega, fun st4 hl4 hr4 k4 s4 ↦ .done _ (.inl ?_)⟩, trivial⟩
  -- The buffer was refused.
  · have h0 : reg st3.data .rax = 0 := by
      have h := hl4.2.1.1
      change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st3.data .rax) (reg st3.data .rax)) (BitVec.ofNat 64 0) = true at h
      rw [zero64] at h
      exact of_decide_eq_true h
    have hx : RefusedExit st4 := refused_raw hl4.2.2.1 (by
      rw [show reg st4.data .rdi = BitVec.ofNat 64 8 from tmpl_reg hl4 (show wBuf.S0.reg .rdi = some (.lit 8) by decide +kernel)]
      decide) ((hown.resolve_right fun h ↦ h.1 h0).2.2)
    exact refused_malloc (i := 33) (by decide) hx (hl2.2.2.2 ▸ a3.answered (· = 0) h0 st4 hr4)
  · obtain ⟨h0, rfl, -⟩ | ⟨-, -, rfl⟩ := hown
    · have h := hl4.2.1.1
      change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st3.data .rax) (reg st3.data .rax)) (BitVec.ofNat 64 0) = false at h
      rw [zero64] at h
      exact absurd h0 (of_decide_eq_false h)
    have tw4 := fun {o v} (hx : hasWord bufT wBuf.S1 0 (o + 8) v = true) ↦ tmpl_word H hrs3 hl4 (o := o) (v := v) hx
    have s34 := (s3.sub (bs' := c.a.ps.proofBlock) fun _ h ↦ h).trans (s4.sub (bs' := c.a.ps.proofBlock) fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h
    have hT4 := s34.transcript he H hT2 k4 fun b hb ↦ ⟨hb, List.mem_cons_of_mem _ hb⟩
    have w := fun {o v : Nat} (ho : o ∈ [632, 1936, 1712, 672, 1760]) (h : FW c st2.data o v) ↦ s34.word (os := [632, 1936, 1712, 672, 1760]) (by decide) ho h
    have hps : FW c st4.data 440 (reg c.m0 .r8).toNat := tw4 (v := .var 22) (by decide +kernel)
    refine ⟨hl4.2.2, σ3, ⟨reg st3.data .rax, [], (0, 0), 0⟩, c.a.ps.heap.proof, by decide, ⟨(s34.rbp.trans s2.rbp).trans b1, (kept_body H).mpr k4, hT4.1, hT4.2⟩,
      tmpl_reg hl4 (show wBuf.S1.reg .rdx = some (.lit 0) by decide +kernel), ⟨w (by decide) hn, hps, w (by decide) hout⟩, ⟨w (by decide) hzp, w (by decide) hzl⟩,
      ⟨tw4 (v := .lit 6) (by decide +kernel), tw4 (v := .var 23) (by decide +kernel), tw4 (v := .var 23) (by decide +kernel)⟩, w (by decide) hinp, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_,
      rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    · interval_cases j
      exacts [tw4 (o := 896) (v := .lit 4) (by decide +kernel), tw4 (o := 904) (v := .lit 4) (by decide +kernel), tw4 (o := 912) (v := .lit 4) (by decide +kernel), tw4 (o := 920) (v := .lit 4) (by decide +kernel)]
    · interval_cases j
      exacts [tw4 (o := 1024) (v := .lit (2 ^ 63)) (by decide +kernel), tw4 (o := 1032) (v := .lit (2 ^ 63)) (by decide +kernel), tw4 (o := 1040) (v := .lit (2 ^ 63)) (by decide +kernel),
        tw4 (o := 1048) (v := .lit (2 ^ 63)) (by decide +kernel)]
    · interval_cases j
      exacts [tw4 (o := 1440) (v := .lit 8) (by decide +kernel), tw4 (o := 1448) (v := .lit 8) (by decide +kernel), tw4 (o := 1456) (v := .lit 8) (by decide +kernel), tw4 (o := 1464) (v := .lit 8) (by decide +kernel)]

#guard_axioms head

end ProverAsm.Bus.X64.Table.Prove.Start
