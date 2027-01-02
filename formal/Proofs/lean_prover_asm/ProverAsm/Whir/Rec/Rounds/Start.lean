module

public import ProverAsm.Whir.Rec.Rounds.Fold
public import ProverAsm.Whir.Rec.Kit.Heap
import ProverAsm.Whir.Rec.Kit.Arg
import ProverAsm.Commit.X64.LeafHash.Basic
import ProverAsm.Heavy

/-!
# The start of a level's rounds (x86-64)

- `level_blocks`: the held blocks at a level's start, listed: the folded polynomial's, the weight's, the old challenges', the opened commitment's and the `ProverState`'s.
- `rounds_start`: from a level's start (directive 2246) each run comes to the first round (directive 2303) with a buffer for four challenges and the first round's message, or stops at a refused allocation.
-/

namespace ProverAsm.Whir.Rec.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Transcript (Holds)
open ProverAsm.Model.Whir.Recursive (LevelState msgSum roundMsgLsb_eq)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

public section

theorem oneA : OneRegion atA recFrame 8 := ⟨rfl, rfl, rfl, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, by decide⟩
theorem oneR : OneRegion atR recFrame 8 := ⟨rfl, rfl, rfl, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem oneM : OneRegion atM recFrame 8 := ⟨rfl, rfl, rfl, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, fun _ h ↦ absurd h List.not_mem_nil⟩

theorem callee_round : "_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir13round_msg_lsb" ∈ recCallees := callee_of_site 2278 (by decide +kernel) (by decide +kernel)
theorem site_alloc : (2260, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel

theorem and_same (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by simp [BinOp.apply, ext_W64, low_W64]

/-- A word of memory is some 64-bit value. -/
theorem word_bv [Kraken.Labels] {d : DataMem} {x : BitVec 64} {v : Nat} (h : WordAt d x 8 v) : ∃ w : BitVec 64, w.toNat = v := by
  have := ProverAsm.Commit.X64.LeafHash.wordOf_lt d x (n := 8) (by decide)
  rw [h.2] at this
  exact ⟨BitVec.ofNat 64 v, toNat64 this⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {i : Nat} {before : LevelState} {level : Whir.Level}

/-- **The number of folds of level `i`** in the configuration's buffer, off the stack. -/
theorem folds_word (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) {f : Nat} (hk : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m) (hl : a.levels[i]? = some level) :
    WordAt m.dmem (off a.configBufs.folds (8 * i)) 8 level.fold ∧ NoWrap (off a.configBufs.folds (8 * i)) 8 ∧ ∀ q, InRange (off a.configBufs.folds (8 * i)) 8 q → ¬ scratchRet m0 S q := by
  obtain ⟨hrt, -, -, -, -, -, hcfg, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -⟩ := hE.pre
  obtain ⟨-, ⟨-, hw, hu⟩, -⟩ := hcfg
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hl
  have hi' : i < (a.levels.map (·.fold)).length := by rwa [List.length_map]
  have hu := hu i hi'
  rw [List.getElem_map, he] at hu
  have hr : (a.configBufs.folds, 8 * a.levels.length) ∈ a.regions.tail := by simp [RecArgs.regions, ConfigBufs.regions]
  have hr' : (a.configBufs.folds, 8 * a.levels.length) ∈ a.regions ++ a.owned ++ a.psBufs.blocks := by
    rw [List.append_assoc]
    exact List.mem_append_left _ (List.mem_of_mem_tail hr)
  rw [List.length_map] at hw
  unfold NoWrap at hw
  have e : (off a.configBufs.folds (8 * i)).toNat = a.configBufs.folds.toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
  have hin : ∀ {q}, InRange (off a.configBufs.folds (8 * i)) 8 q → InRange a.configBufs.folds (8 * a.levels.length) q := fun {q} hq ↦ by
    have hq := (inRange_iff (by omega)).mp hq
    exact (inRange_iff (by omega)).mpr (by omega)
  have hv := ProverAsm.Bus.X64.wordAt_of_usizeAt hu
  exact ⟨hv.of_agree fun j hj ↦ arg_keep hE hk hr (hv.1 j hj) (hin (inRange_lt' hj)), by unfold NoWrap; omega, fun q hq ↦ Fragment.not_scratchRet_of_offStack hrt.1 (hreg.1 _ hr').1 (hin hq)⟩

/-- **The held blocks at a level's start.** -/
theorem level_blocks (h : AtLevel rt S σ T pool wp tb cell sc a m0 σ' own i level before m) (hps : before.p.size = 2 ^ before.mu) (hws : before.w.size = 2 ^ before.mu) :
    ∃ lines sp pb pp pw np nw Rold KB, ∃ co rp : BitVec 64, CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines ([(pp, np), (pw, nw)] ++ ((Rold ++ KB) ++ pb.blocks)) m ∧
      (24 * 2 ^ before.mu ≤ np ∧ 24 * 2 ^ before.mu ≤ nw) ∧ Tabs m0 (2 ^ before.mu) pp pw before.p before.w m ∧ Holds before.ps.fs sp ∧ ProverStateAt m.dmem a.ps sp before.ps.proof before.ps.openings pb ∧
      FrWord m0 688 co.toNat m ∧ FrWord m0 696 rp.toNat m ∧ (co = 0 ∧ Rold = [] ∨ co ≠ 0 ∧ ∃ nr, Rold = [(rp, nr)]) ∧ KB.map (·.1) = openedBufs a m0 i m ∧ Stays own KB (openedBufs a m0 i m) := by
  obtain ⟨lines, hk⟩ := h.base.kept
  obtain ⟨sp, pb, hh, hst, hpb, hnd, hheld⟩ := h.base.transcript
  obtain ⟨⟨pp, hv, hpH⟩, ⟨rp, hrv, -⟩, pw, hwp, hwE, hwH⟩ := h.base.tables
  obtain ⟨c, hc0, hcw⟩ := h.base.capW
  obtain ⟨cw, hcw'⟩ := word_bv hcw
  obtain ⟨cr, -, -, -, -, -, r0, r8, -⟩ := vec_words hrv.1
  have hn0 : 0 < 2 ^ before.mu := Nat.two_pow_pos _
  have e496 : frBuf m0 496 504 m = [pp] := by
    unfold frBuf
    rw [show fr m0 504 = off (fr m0 496) 8 from fr_off 496 8]
    exact bufAt_vec (by rw [Array.length_toList, hps]; exact hn0) hv.1
  have e184 : frBuf m0 184 464 m = [pw] := by
    unfold frBuf bufAt
    rw [hcw.2, ite_eq_right hc0, hwp.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e688 : frBuf m0 688 696 m = if BitVec.ofNat 64 cr = 0 then [] else [rp] := by
    unfold frBuf bufAt
    rw [r0.2, show wordOf m.dmem (fr m0 696) 8 = rp.toNat from r8.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    by_cases h0 : BitVec.ofNat 64 cr = 0
    · rw [ite_eq_left h0, ite_eq_left (by rw [h0]; rfl)]
    · rw [ite_eq_right h0, ite_eq_right (show ¬ (BitVec.ofNat 64 cr).toNat = 0 from fun hx ↦ h0 (BitVec.eq_of_toNat_eq hx))]
  have elev : levelBufs m0 m = pw :: pp :: frBuf m0 688 696 m := by unfold levelBufs; rw [e184, e496]; rfl
  rw [elev] at hnd hheld
  obtain ⟨Bs, hB1, hB2⟩ := exists_blocks hheld
  rw [← hB1, ← List.map_append] at hnd
  have hBn := List.Nodup.of_map _ hnd
  have hB1' := hB1
  rw [List.cons_append, List.cons_append] at hB1'
  obtain ⟨b1, Bs1, rfl, hb1, hB1'⟩ := List.map_eq_cons_iff.mp hB1'
  obtain ⟨b2, Bs2, rfl, hb2, hB1'⟩ := List.map_eq_cons_iff.mp hB1'
  obtain ⟨Rold, KB, rfl, hR, hKB⟩ := List.map_eq_append_iff.mp hB1'
  obtain ⟨p1, nw⟩ := b1
  obtain ⟨p2, np⟩ := b2
  obtain rfl : p1 = pw := hb1
  obtain rfl : p2 = pp := hb2
  have size : ∀ {q : BitVec 64} {n x : Nat}, (q, n) ∈ own → Held own q x → 0 < x → x ≤ n := fun {q n x} h1 h2 h3 ↦ by
    rcases h2 with h2 | ⟨b, h4, h5, h6⟩
    · omega
    · have := own_inj hk.own hk.la h4 h1 h5
      rw [this] at h6
      exact h6
  refine ⟨lines, sp, pb, _, _, np, nw, Rold, KB, BitVec.ofNat 64 cr, rp, kept_sub hk (fun b hb ↦ ?_) ?_, ⟨size (hB2 (p2, np) (by simp)) (by rw [Array.length_toList, hps] at hpH; exact hpH) (by omega),
    size (hB2 (p1, nw) (by simp)) (by rw [hws] at hwH; exact hwH) (by omega)⟩, ⟨hv, hwE, hwp, ⟨cw, fun h0 ↦ hc0 (by rw [← hcw', h0]; rfl), by rw [hcw']; exact hcw⟩, hps, hws⟩, hh, hst, r0, r8, ?_, hKB, fun b hb hm ↦ ?_⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hb
    rcases hb with rfl | rfl | (hb | hb) | hb
    · exact hB2 _ (by simp)
    · exact hB2 _ (by simp)
    · exact hB2 _ (by simp [hb])
    · exact hB2 _ (by simp [hb])
    · exact hpb _ hb
  · exact (List.Perm.swap _ _ _).nodup_iff.mp hBn
  · rw [e688] at hR
    by_cases h0 : BitVec.ofNat 64 cr = 0
    · rw [ite_eq_left h0] at hR
      exact .inl ⟨h0, List.map_eq_nil_iff.mp hR⟩
    · rw [ite_eq_right h0] at hR
      obtain ⟨b, B, rfl, h1, h2⟩ := List.map_eq_cons_iff.mp hR
      obtain rfl := List.map_eq_nil_iff.mp h2
      exact .inr ⟨h0, b.2, by rw [← h1]⟩
  · rw [← hKB] at hm
    obtain ⟨b', h1, h2⟩ := List.mem_map.mp hm
    rwa [own_inj hk.own hk.la hb (hB2 b' (by simp [h1])) h2.symm]

end

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {k i : Nat} {before : LevelState} {level : Whir.Level} {s0 st : MachineState}

/-- **The start of a level's rounds.** -/
theorem rounds_start (hp : Placed recCode k) (hround : ProverX64V3Clmul.Whir.Rounds.RoundSpec rt Sr cell tb) (halloc : RustAllocSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hps : before.p.size = 2 ^ before.mu) (hws : before.w.size = 2 ^ before.mu)
    (hmu : 4 ≤ before.mu) (hmu' : before.mu ≤ 31) (hv : a.levels[i]? = some level) (hf4 : level.fold = 4) (h : AtLevel rt S σ T pool wp tb cell sc a m0 σ' own i level before st.data)
    (hpc : st.pc = Host.addrOf (k + 2246)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 2303) ∧ ∃ rb Rold KB, ∃ co rp : BitVec 64, RoundAt rt S σ T pool wp tb cell sc a m0 st.data (Rold ++ KB) rb before 0 st'.data ∧
      FrWord m0 688 co.toNat st.data ∧ FrWord m0 696 rp.toNat st.data ∧ (co = 0 ∧ Rold = [] ∨ co ≠ 0 ∧ ∃ nr, Rold = [(rp, nr)]) ∧ KB.map (·.1) = openedBufs a m0 i st.data ∧
      Stays own KB (openedBufs a m0 i st.data)) ∨ StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨lines, sp, pb, pp, pw, np, nw, Rold, KB, co, rp, hk, hnw, hT, hh, hst, hco, hrp, hold, hKB, hstay⟩ := level_blocks h hps hws
  set n := 2 ^ before.mu with hn
  have hn0 : 0 < n := Nat.two_pow_pos _
  have hnl : n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hmu'
  have heven : n % 2 = 0 := by
    rw [hn, show before.mu = before.mu - 1 + 1 by omega, Nat.pow_succ]
    exact Nat.mul_mod_left _ _
  set own2 := [(pp, np), (pw, nw)] ++ ((Rold ++ KB) ++ pb.blocks) with hown2
  have hplen : before.p.toList.length = n := by rw [Array.length_toList, hps]
  have hwlen : before.w.toList.length = n := by rw [Array.length_toList, hws]
  obtain ⟨cap, hc63, hcl, hpp0, hpp8, hcU, c0, c8, c16⟩ := vec_words hT.poly.1
  -- To the allocation.
  obtain ⟨f1, f2, f3⟩ := folds_word hE hk hv
  rw [hf4] at f1
  have hi64 : i < 2 ^ 64 := by rw [← h.reg9]; exact BitVec.isLt _
  have hfx := h.base.fixed
  have hrs := hk.rsp
  have w2080 : WordAt st.data.dmem (fr m0 2080) 8 a.configBufs.folds.toNat := by
    have hw := hfx.words (2080, a.configBufs.folds.toNat) (by simp [recFixed])
    rw [hrs] at hw
    exact hw
  have w536 : WordAt st.data.dmem (fr m0 536) 8 (BitVec.ofNat 64 384307168202282325).toNat := by
    have hw := hfx.words (536, (2 ^ 63 - 1) / 24) (by simp [recFixed])
    rw [hrs, show (2 ^ 63 - 1) / 24 = (BitVec.ofNat 64 384307168202282325).toNat by decide] at hw
    exact hw
  let g := gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [off a.configBufs.folds (8 * i), reg st.data .r15, BitVec.ofNat 64 i, a.configBufs.folds]
  have hA : WideAt m0 recFrame [(off a.configBufs.folds (8 * i), 8)] atS g := rfl
  have b1 : ∀ {d : MachineData}, (atS.envAt k g d).base 1 = off a.configBufs.folds (8 * i) := fun {d} ↦ wide_base' (i := 0) (r := (off a.configBufs.folds (8 * i), 8)) hA rfl
  have hEx : Extra S m0 st.data [(off a.configBufs.folds (8 * i), 8)] := ⟨fun r hr ↦ List.mem_singleton.mp hr ▸ ⟨fun j hj ↦ by simpa using f1.1 j hj, f2, Nat.succ_pos 7⟩, fun r hr ↦ List.mem_singleton.mp hr ▸ f3, List.pairwise_singleton _ _⟩
  obtain ⟨okS1, okS⟩ := wS_ok
  refine wide_walk H hk hS8 hp wS hA hEx hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [atS, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · refine hk.rsp.trans ((wide_ptr hA 0).trans ?_).symm
      simp [slot]
    · rfl
    · exact BitVec.eq_of_toNat_eq (h.reg9.trans (toNat64 hi64).symm)
    · exact h.reg13.trans (wide_ptr hA 3136).symm
  · simp only [atS, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact wide_w hA w2080
    · exact wide_w hA w536
    · refine ⟨rfl, ?_⟩
      show WordAt _ ((atS.envAt k g st.data).base 1 + BitVec.ofNat 64 0) 8 4
      rw [b1, show ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x from fun x ↦ BitVec.add_zero x]
      exact f1
  · obtain rfl := List.mem_singleton.mp hp'
    show BinOp.apply .add .W64 a.configBufs.folds (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 8)) = (atS.envAt k g st.data).base 1 + BitVec.ofInt 64 0
    rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64, off]
    rw [BitVec.ofNat_mul, BitVec.mul_comm]
  obtain ⟨hk1, hf1, hx1⟩ := wide_leaf (f' := recFrame + 8) (o := 0) H hAr hk (by omega) hS8 hA hEx hl1 (rgv (al okS 0 rfl)) (by omega) okS1 (fun p hp' ↦ .inl (by
    obtain rfl := List.mem_singleton.mp hp'
    exact ⟨rfl, by decide⟩))
  have hs1 := ownSame_off (fun q hq ↦ hx1 q hq fun p hp' i r e ↦ by
    obtain rfl := List.mem_singleton.mp hp'
    cases e) (off_stack H hk)
  have hreg1 := fun {r : Reg64} {v : NativeRustcX64.Sym} (i : Nat) (h : _) ↦ leaf_reg (r := r) (v := v) hl1 (rgv (al okS i h))
  have hdi1 : (reg st1.data .rdi).toNat = 96 := by rw [hreg1 1 rfl]; rfl
  have hsi1 : (reg st1.data .rsi).toNat = 8 := by rw [hreg1 2 rfl]; rfl
  refine lib_step (halloc σ') hl1.2.2.1 ⟨hk1.rtPre H (by omega) hSr, by rw [hdi1]; decide, by rw [hsi1]; exact ⟨3, rfl⟩, hk1.rule H (by decide) (by omega)⟩ hr1 fun st2 hpc2 hsp2 hq2 hr12 hr2 ↦ ?_
  have hret2 : retOf st1.data = Host.addrOf (k + (2260 + 1)) := hl1.2.2.2
  obtain ⟨⟨σ2, hal⟩, hdf2⟩ := hq2
  rw [hdi1, hsi1] at hal
  obtain ⟨hf2, hs2, hsv2, hcase⟩ := alloc_back H hAr hk1 (by omega) hSr hal hdf2 (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk1.rsp hsp2)
  have hpc2' := hpc2
  rw [hret2] at hpc2
  have hf12 := hf1.trans hf2
  have hs12 := hs1.trans hs2
  have hs12' := hs12.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  have hT2 := hT.move hf12 (by decide) hs12' hnw (by simp [hown2]) (by simp [hown2])
  set rb := reg st2.data .rax with hrb
  let g2 := gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [rb, reg st.data .r15, pp, BitVec.ofNat 64 before.p.toList.length, pw]
  have hg2 : g2 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  have hreg2 : rspOf st2.data = rspOf m0 - BitVec.ofNat 64 recFrame → ∀ p ∈ atA.regs, reg st2.data p.1 = p.2.eval (atA.envAt k g2 st2.data) := fun hsp p hp' ↦ by
    simp only [atA, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    · refine hsp.trans ((ptr_slot oneA hg2 0).trans ?_).symm
      simp [slot]
    · rfl
    · exact (hsv2 .rbx rfl).trans (hreg1 3 rfl)
    · exact (hsv2 .r12 rfl).trans (hreg1 4 rfl)
    · exact (hsv2 .r14 rfl).trans (hreg1 5 rfl)
    · exact (hsv2 .r15 rfl).trans (hreg1 6 rfl)
  have hwd2 : ∀ w ∈ atA.words, WordAt st2.data.dmem (slot m0 recFrame (w.off - 8)) 8 (w.v.eval (atA.envAt k g2 st2.data)).toNat := fun w hw ↦ by
    simp only [atA, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hf12.word (o := 504) (by decide) (by decide) c8
    · exact hf12.word (o := 512) (by decide) (by decide) c16
    · exact hT2.wp
  obtain ⟨okA0, okA1, okA⟩ := wA_ok
  rcases hcase with ⟨h0, why, hk2⟩ | ⟨h0, hal8, hno, hk2⟩
  · -- The allocation was refused.
    refine frame_walk (s0 := st2) H hAr hk2 hS8 hp wA oneA hg2 hpc2 (hreg2 hk2.rsp) hwd2 ⟨trivial, rfl, trivial⟩ (.refl _) ⟨fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 _ ↦ absurd ((and_same _).trans h0) (cond_ne hl3.2.1.1), trivial⟩
    have ok := List.all_eq_true.mp okA0 _ (List.mem_singleton_self _)
    simp only [Bool.and_eq_true] at ok
    obtain ⟨hk3, -, -⟩ := frame_leaf (f' := recFrame) (o := 8) H hAr hk2 (by omega) hS8 oneA hg2 hl3 (rgv ok.1.2) (by omega) ok.1.1 (by decide)
    have hgR : gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [] 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
    refine frame_walk H hAr hk3 hS8 hp wR oneR hgR hl3.2.2 (fun p hp' ↦ ?_) (fun w hw ↦ absurd hw List.not_mem_nil) ⟨rfl, trivial⟩ hr3 ⟨fun st4 hl4 hr4 ↦ ?_, trivial⟩
    · simp only [atR, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · refine hk3.rsp.trans ((ptr_slot oneR hgR 0).trans ?_).symm
        simp [slot]
      · exact leaf_reg hl3 (rgv ok.2)
    · refine .done _ (.inr (rec_lib (fails := (· = 0)) site_alloc rfl hr1 hl1.2.2.1 hret2 hr12 hpc2' hsp2 h0 hr4 (.inl ⟨hl4.2.2.1, ?_, why⟩)))
      rw [leaf_reg hl4 (rgv wR_ok)]
      exact (show BitVec.ofNat 64 8 ≠ 0 by decide)
  · -- The buffer of the challenges.
    refine frame_walk H hAr hk2 hS8 hp wA oneA hg2 hpc2 (hreg2 hk2.rsp) hwd2 ⟨trivial, rfl, trivial⟩ hr2 ⟨fun st3 hl3 _ ↦ absurd ((and_same _).symm.trans (cond_zero hl3.2.1.1)) h0, fun st3 hl3 hr3 ↦ ?_, trivial⟩
    obtain ⟨hk3, hf3, hx3⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr hk2 (by omega) hS8 oneA hg2 hl3 (rgv (al okA 0 rfl)) (by omega) okA1 (by decide)
    have hs3 := ownSame_off hx3 (off_stack H hk2)
    have hreg3 := fun {r : Reg64} {v : NativeRustcX64.Sym} (i : Nat) (h : _) ↦ leaf_reg (r := r) (v := v) hl3 (rgv (al okA i h))
    have fr3 := fun {o : Nat} {v : NativeRustcX64.Sym} (h : hasWord atA wA.S1 0 (o + 8) v = true) ↦ leaf_fr oneA hg2 hl3 h
    have hsub : ∀ b ∈ (a.ps, proverStateBytes) :: own2, b ∈ (a.ps, proverStateBytes) :: (rb, 96) :: own2 := fun b hb ↦
      (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
    have hs13 := hs12.trans (hs3.sub hsub)
    have hf13 := hf12.trans hf3
    have hT3 := hT2.move hf3 (by decide) ((hs3.sub hsub).sub fun _ hb ↦ List.mem_cons_of_mem _ hb) hnw (by simp [hown2]) (by simp [hown2])
    have hpm : (pp, np) ∈ (rb, 96) :: own2 := by simp [hown2]
    have hwm : (pw, nw) ∈ (rb, 96) :: own2 := by simp [hown2]
    have hnd := own_nodup hk.own hk.la
    have hne : pp ≠ pw := fun he ↦ by
      have := own_inj hk.own hk.la (b := (pp, np)) (b' := (pw, nw)) (by simp [hown2]) (by simp [hown2]) he
      exact (List.nodup_cons.mp hnd).1 (by rw [this]; simp)
    have hrdi : reg st3.data .rdi = fr m0 1168 := (hreg3 1 rfl).trans (ptr_slot oneA hg2 1168)
    have h15 : (reg st.data .r15).toNat = n := h.size
    refine call_step (hround σ2 T pool wp { sc with lines := lines } before.p.toList before.w.toList htb) hl3.2.2.1
      (round_pre hE hI htb hk3 hSr0 hrdi (hreg3 2 rfl) (by rw [hreg3 3 rfl]; exact toNat64 (by rw [hplen]; omega)) (hreg3 4 rfl) (by rw [hreg3 5 rfl, hplen]; exact h15) (hwlen.trans hplen.symm) (by rw [hplen]; exact hn0)
        (by rw [hplen]; exact heven) hT3.poly.2 hT3.weight ⟨np, by rw [hplen]; exact hnw.1, hpm⟩ ⟨nw, by rw [hplen]; exact hnw.2, hwm⟩ hne) hr3
      (fun st4 hpc4 hsp4 hq4 hr4 ↦ ?_) fun st' h1 h2 ↦ .inr (rec_sub callee_round hr3 hl3.2.2.1 h1 h2)
    rw [hl3.2.2.2] at hpc4
    obtain ⟨σ4, lines4, hk4, hf4, hs4, hmsg, hsv4⟩ := round_back H hAr hk3 hSr hsp4 hrdi hq4
    rw [Array.toArray_toList, Array.toArray_toList, roundMsgLsb_eq] at hmsg
    have hT4 := hT3.move hf4 (by decide) ((hs4.sub hsub).sub fun _ hb ↦ List.mem_cons_of_mem _ hb) hnw (by simp [hown2]) (by simp [hown2])
    -- To the loop.
    have hgM : gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [] 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
    obtain ⟨okM1, okM⟩ := wM_ok
    refine frame_walk H hAr hk4 hS8 hp wM oneM hgM hpc4 (fun p hp' ↦ ?_) (fun w hw ↦ absurd hw List.not_mem_nil) ⟨trivial, trivial⟩ hr4 ⟨fun st5 hl5 hr5 ↦ ?_, trivial⟩
    · simp only [atM, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · refine hk4.rsp.trans ((ptr_slot oneM hgM 0).trans ?_).symm
        simp [slot]
      · exact (hsv4 .r15 rfl).trans (hreg3 6 rfl)
    obtain ⟨hk5, hf5, hx5⟩ := frame_leaf (f' := recFrame) (o := 8) H hAr hk4 (by omega) hS8 oneM hgM hl5 (rgv (al okM 0 rfl)) (by omega) okM1 (by decide)
    have hs5 := ownSame_off hx5 (off_stack H hk4)
    have hreg5 := fun {r : Reg64} {v : NativeRustcX64.Sym} (i : Nat) (h : _) ↦ leaf_reg (r := r) (v := v) hl5 (rgv (al okM i h))
    have hT5 := hT4.move hf5 (by decide) ((hs5.sub hsub).sub fun _ hb ↦ List.mem_cons_of_mem _ hb) hnw (by simp [hown2]) (by simp [hown2])
    have hs15 := (hs13.trans (hs4.sub hsub)).trans (hs5.sub hsub)
    have hs15' := hs15.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
    have hf45 := hf4.trans hf5
    have hlb := hk5.la.2.2 _ (hk5.own.live (rb, 96) List.mem_cons_self)
    have hv3 : ProverAsm.Statement.Commit.VecAt st3.data.dmem (fr m0 136) rb 0 := vec_of (cap := 4) (fr3 (o := 136) (al okA 9 rfl)) (fr3 (o := 144) (al okA 10 rfl)) (fr3 (o := 152) (al okA 11 rfl)) (by decide) (by decide) h0 hal8
    have hu3 : UsizeAt st3.data.dmem (fr m0 136) 4 := ProverAsm.Bus.X64.usizeAt_of_wordAt (fr3 (o := 136) (al okA 9 rfl)) (by decide)
    have e136 := hf45.fr (o := 136) (n := 24) (by decide) (by decide)
    have hpm' : [(pp, np), (pw, nw)] ++ (rb, 96) :: ((Rold ++ KB) ++ pb.blocks) |>.Perm ((rb, 96) :: own2) := List.perm_middle
    refine .done _ (.inl ⟨hl5.2.2, rb, Rold, KB, co, rp, ⟨σ4, lines4, pb, sp, pp, pw, np, nw, hnw, ?_, hT5, fun _ ↦ ?_, ?_, ?_, ?_⟩, hco, hrp, hold, hKB, hstay⟩)
    · exact
        { kept := kept_sub hk5 (fun b hb ↦ hpm'.mem_iff.mp hb) (hpm'.nodup_iff.mpr (own_nodup hk5.own hk5.la))
          frame := (hf13.trans hf45).mono (by decide)
          os := hs15'.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)
          holds := hh
          state := Eqs.proverState (own := own2) (Eqs.ofOwn hs15 (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) hs15' (fun b hb ↦ by simp [hown2, hb]) hst
          rs := ⟨⟨e136.vec hv3, ⟨hlb.2.1.trans' (by show _ + 0 ≤ _; exact Nat.le_add_right _ _), fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩⟩, (e136.mono (by decide)).usize hu3⟩
          neg := by
            have hw : WordAt st5.data.dmem (fr m0 16) 8 (BitVec.ofNat 64 (2 ^ 64 - 4)).toNat := leaf_fr oneM hgM hl5 (al okM 6 rfl)
            rwa [toNat64 (by decide)] at hw
          r12 := hreg5 2 rfl
          r15 := hreg5 3 rfl }
    · exact (hf5.fr (o := 1168) (n := 48) (by decide) (by decide)).es hmsg
    · exact (hreg5 4 rfl).trans ((hsv4 .r13 rfl).trans ((hreg3 8 rfl).trans ((hsv2 .r13 rfl).trans ((hreg1 7 rfl).trans (wide_ptr hA 3136)))))
    · exact (hreg5 1 rfl).trans (ptr_slot oneM hgM 3184)
    · rw [(hreg5 5 rfl).trans ((hsv4 .r14 rfl).trans (hreg3 7 rfl))]
      exact h15

end

#guard_axioms rounds_start

end ProverAsm.Whir.Rec.Rounds
