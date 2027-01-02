module

public import ProverAsm.Whir.Open.Active.Ranges
import all ProverAsm.Whir.Open.Active.Walks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Heavy

/-!
# The claims' ranges: the loop (x86-64)

- `range_known`: from directive 3033 to 3080, the two searches. `range_room`: to 3016, the range's ends, and room in the `Vec`. `range_write`: to 3033 or 2997, the range is written.
- `ranges_enter`: from 2986. `ranges_all`: from 2986 to 2997, or to a refused allocation.
-/

namespace ProverAsm.Whir.Open.Active

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverAsm.Whir.Open.Claims (go_reg go_word go_word' eqN ultN range_ex off_inj built_of_mid word_of)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {k c n : Nat}
  {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite} {gp : BitVec 64}

local notation "Find'" => AtFind rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw
local notation "Range'" => AtRange rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw
local notation "Push'" => AtRangePush rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw
local notation "Ranged'" => AtRanged rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw

/-- **The two searches**, from directive 3033 to 3080. -/
theorem range_known (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (h : Range' σ' own c gp st.data) (hpc : st.pc = Host.addrOf (k + 3033)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3080) ∧ Find' σ' own c gp z.data ∧ ∃ n, n ≤ blocks a ∧ reg z.data .r12 = BitVec.ofNat 64 (rangeOf (openClaims a).1 (blocks a) c).1 ∧
      (rangeOf (openClaims a).1 (blocks a) c).2 = min ((n + 7) / 8 * 8) (blocks a) ∧ reg z.data .r15 = BitVec.ofNat 64 n) st := by
  have hm : maxStackedClaims = 512 := rfl
  have hbl := blocks_le (a := a) (Blocks.stack_facts E.pre).2.1
  have hbp := blocks_pos a
  have hc := h.count
  have hlt : (a.rest.length - c) * blocks a ≤ 511 * 2 ^ 20 := Nat.mul_le_mul (by omega) hbl
  have hge : blocks a ≤ (a.rest.length - c) * blocks a := Nat.le_mul_of_pos_left _ (by omega)
  have hse : (a.rest.length - c) * blocks a - blocks a = (a.rest.length - (c + 1)) * blocks a := by rw [show a.rest.length - (c + 1) = a.rest.length - c - 1 by omega, Nat.sub_one_mul]
  let g := ghosts m0 openFrame [off gp (24 * (c * blocks a) + 16), BitVec.ofNat 64 (blocks a), BitVec.ofNat 64 ((a.rest.length - c) * blocks a), off gp (24 * ((c + 1) * blocks a)) - 8#64, BitVec.ofNat 64 (openLane a - 10)]
  have hrs : atR.regions g = frameReg m0 openFrame 16 :: [] := rfl
  refine built_go E h.built [] (fun _ hb ↦ (nomatch hb)) wR hrs trivial .nil hpc rfl ⟨h.rdi, h.rsi, h.r8, h.rbx, h.rbp, trivial⟩ trivial trivial trivial trivial trivial ⟨trivial, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, trivial⟩
  have B2 := h.built.leaf (more' := (5256, gp.toNat) :: rangeWords a pw) hK (fun _ hb ↦ (nomatch hb)) [(0, 40, 48), (0, 64, 72)] (by decide +kernel) (by decide +kernel) (frame_writes (by decide +kernel)) (by decide +kernel) rfl (fun _ h ↦ h)
  have w32 := go_word hrs hl 32 (.var 18) (n := (off gp (24 * (c * blocks a) + 16)).toNat) (by decide +kernel) rfl
  have w56 := go_word hrs hl 56 (.bin .sub .W64 (.var 20) (.var 19)) (n := (a.rest.length - (c + 1)) * blocks a) (by decide +kernel) (by
    show (BinOp.sub.apply .W64 (BitVec.ofNat 64 ((a.rest.length - c) * blocks a)) (BitVec.ofNat 64 (blocks a))).toNat = _
    rw [sub_lit hge, hse]
    exact natW (by omega))
  have F1 : Find' σ' own c gp z.data := ⟨((B2.add w56).add w32).sub fun w hw ↦ by
      simp only [List.mem_cons] at hw ⊢
      tauto, h.size, h.count, go_reg hl .rsi (.var 19) (by decide +kernel) rfl, go_reg hl .rbx (.var 21) (by decide +kernel) rfl, go_reg hl .rbp (.var 22) (by decide +kernel) rfl⟩
  refine (find_first E _ 0 rfl (Nat.zero_le _) (fun _ h ↦ absurd h (Nat.not_lt_zero _)) z F1 (go_reg hl .rdx (.lit 0) (by decide +kernel) rfl) (go_reg hl .rcx (.var 18) (by decide +kernel) rfl) hl.2.2 hz).bind
    fun y ⟨hy, hpy, F2, d, hd, rax, rcx⟩ ↦ ?_
  have hdN := hd.1
  let g2 := ghosts m0 openFrame [BitVec.ofNat 64 d, BitVec.ofNat 64 d, BitVec.ofNat 64 (blocks a), off gp (24 * ((c + 1) * blocks a)) - 8#64, BitVec.ofNat 64 (openLane a - 10)]
  have hrs2 : atG.regions g2 = frameReg m0 openFrame 16 :: [] := rfl
  refine built_go E F2.built [] (fun _ hb ↦ (nomatch hb)) wG hrs2 trivial .nil hpy rfl ⟨rax, rcx, F2.rsi, F2.rbx, F2.rbp, trivial⟩ trivial trivial trivial trivial trivial ⟨trivial, trivial⟩ hy ⟨fun u hl hu hK ↦ ?_, trivial⟩
  have lo := go_reg hl .r12 loSym (by decide +kernel) (x := BitVec.ofNat 64 ((if d < blocks a then d else 0) / 8 * 8)) (by
    show (if (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (blocks a)) (BitVec.ofNat 64 d)) = true then BinOp.and.apply .W64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 18446744073709551608) else BitVec.ofNat 64 0) = _
    rw [eqN (by omega) (by omega), and8 (by omega)]
    by_cases hx : d < blocks a
    · rw [decide_eq_false (by omega), ite_eq_left hx]
      rfl
    · rw [decide_eq_true (by omega), ite_eq_right hx]
      rfl)
  refine (find_last E (blocks a) (Nat.le_refl _) (fun j h1 h2 ↦ absurd h1 (by omega)) u (F2.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rsi (.var 20) (by decide +kernel) rfl) (go_reg hl .rbx (.var 21) (by decide +kernel) rfl)
    (go_reg hl .rbp (.var 22) (by decide +kernel) rfl)) (go_reg hl .rcx (.var 20) (by decide +kernel) rfl) (go_reg hl .rax (.var 21) (by decide +kernel) (by rw [← Nat.succ_mul]; rfl)) lo hl.2.2 hu).mono fun v ⟨hv, hpv, F3, r12, n, hL, r15⟩ ↦ ?_
  have hrg := rangeOf_eq (gamma := (openClaims a).1) (c := c) hd hL
  exact ⟨hv, hpv, F3, n, hL.1, by rw [hrg]; exact r12, by rw [hrg], r15⟩

/-- **The range's ends, and room**, from directive 3080 to 3016. -/
theorem range_room (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hg : GrowOneAbortFor ProverX64V3Clmul.Std.RawVecGrowOne3.entryLabel 16 8 rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims)
    (h : Find' σ' own c gp st.data) (hle : n ≤ blocks a) (r12 : reg st.data .r12 = BitVec.ofNat 64 (rangeOf (openClaims a).1 (blocks a) c).1) (hhi : (rangeOf (openClaims a).1 (blocks a) c).2 = min ((n + 7) / 8 * 8) (blocks a))
    (r15 : reg st.data .r15 = BitVec.ofNat 64 n) (hpc : st.pc = Host.addrOf (k + 3080)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 3016) ∧ ∃ σ2 own2, Push' σ2 own2 c gp z.data)) st := by
  have hm : maxStackedClaims = 512 := rfl
  have hbl := blocks_le (a := a) (Blocks.stack_facts E.pre).2.1
  have hc := h.count
  have B := h.built
  obtain ⟨rp, hv⟩ := B.terms.2.1
  rw [ofr_off] at hv
  have hv : VecOfAt st.data.dmem (ofr m0 5272) rp 16 8 (RangeAt st.data.dmem) (rangeTerms a c).ranges := hv
  obtain ⟨⟨cap, c0, c1, c2⟩, -, c4, -⟩ := id hv
  rw [ranges_len] at c1 c4
  have w1 := wordAt_of_usizeAt c0
  have w2 := wordAt_of_usizeAt c4
  rw [ofr_off] at w2
  let g := ghosts m0 openFrame [BitVec.ofNat 64 n, BitVec.ofNat 64 (blocks a), off gp (24 * ((c + 1) * blocks a)) - 8#64, BitVec.ofNat 64 (openLane a - 10), BitVec.ofNat 64 (rangeOf (openClaims a).1 (blocks a) c).1, BitVec.ofNat 64 cap, BitVec.ofNat 64 c]
  have hrs : atP.regions g = frameReg m0 openFrame 16 :: [] := rfl
  have hcmp : CmpOp.eq.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 cap) = decide (c = cap) := eqN (by omega) (by omega)
  have hev : hiSym.eval (atP.envAt k g st.data) = BitVec.ofNat 64 (rangeOf (openClaims a).1 (blocks a) c).2 := by
    show (if CmpOp.ult.apply .W64 (BitVec.ofNat 64 (blocks a)) (BinOp.and.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 7) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 18446744073709551608)) = true then BitVec.ofNat 64 (blocks a)
      else BinOp.and.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 7) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 18446744073709551608)) = _
    rw [addW, ← BitVec.ofNat_add, and8 (by omega), ultN (by omega) (by omega), hhi, Nat.add_comm 7 n]
    by_cases hx : blocks a < (n + 7) / 8 * 8
    · rw [decide_eq_true hx, Nat.min_eq_right (by omega)]
      rfl
    · rw [decide_eq_false hx, Nat.min_eq_left (by omega)]
      rfl
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wP hrs trivial .nil hpc rfl ⟨r15, h.rsi, h.rbx, h.rbp, r12, trivial⟩ ⟨word_in (n := 16) (o := 5272) w1 (natW (by omega)), word_in (n := 16) (o := 5288) w2 (natW (by omega)), trivial⟩
    trivial trivial trivial trivial ⟨trivial, rfl, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, fun z hl hz hK ↦ ?_, trivial⟩
  · have h1 : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 cap)) = true := hl.2.1.1
    rw [hcmp] at h1
    have h1 := of_decide_eq_false ((Bool.not_eq_true' _).mp h1)
    have B2 := B.leaf hK (fun _ hb ↦ (nomatch hb)) [] (by decide +kernel) (by decide +kernel) (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun _ h ↦ h)
    obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) [] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (fun _ h ↦ (nomatch h))
    have he : Eqs st.data.dmem z.data.dmem (ofr m0 5272) 24 := Eqs.ofFrame k2.frame (by decide +kernel) (by decide)
    exact .done _ (.inr ⟨hz, hl.2.2, σ', own, B2, ⟨rp, cap, vec_keep_plain hv he (k2.held.sub fun b hb ↦ List.mem_filter.mpr ⟨B.ranges_nodup.2 b hb, rfl⟩) fun _ _ ↦ rangeAt_eqs, (he.mono (by decide)).usize c0, by omega⟩,
      go_reg hl .r14 (.var 24) (by decide +kernel) rfl, go_reg hl .r12 (.var 22) (by decide +kernel) rfl, go_reg hl .r15 hiSym (by decide +kernel) hev, go_reg hl .rbx (.var 20) (by decide +kernel) rfl, go_reg hl .rbp (.var 21) (by decide +kernel) rfl⟩)
  have h1 : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 cap)) = false := hl.2.1.1
  rw [hcmp] at h1
  have h1 : c = cap := of_decide_eq_true (by simpa using h1)
  subst h1
  have hc := leaf_call hK [(0, 0, 8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ranges_grown (calls := calls) (len := c) E hg hSr B hv c0 (ranges_len a c) (by omega) hc (by decide +kernel) (by decide +kernel) rfl (fun _ h ↦ h) hl.2.2.1 (go_reg hl .rdi (.ptr 0 5280) (by decide +kernel) (Blocks.ofr_ptr 5272)) hz
    (fun r σ3 own3 q' cap' hpc2 hsv hr2 B2 hvg u0 hlt ↦ ?_) fun z hz ↦ .inl hz
  have r14 := (hsv .r14 rfl).trans (go_reg hl .r14 (.var 24) (by decide +kernel) rfl)
  have r12 := (hsv .r12 rfl).trans (go_reg hl .r12 (.var 22) (by decide +kernel) rfl)
  have r15 := (hsv .r15 rfl).trans (go_reg hl .r15 hiSym (by decide +kernel) hev)
  have rbx := (hsv .rbx rfl).trans (go_reg hl .rbx (.var 20) (by decide +kernel) rfl)
  have rbp := (hsv .rbp rfl).trans (go_reg hl .rbp (.var 21) (by decide +kernel) rfl)
  let g2 := ghosts m0 openFrame [BitVec.ofNat 64 c, BitVec.ofNat 64 (rangeOf (openClaims a).1 (blocks a) c).1, BitVec.ofNat 64 (rangeOf (openClaims a).1 (blocks a) c).2, off gp (24 * ((c + 1) * blocks a)) - 8#64, BitVec.ofNat 64 (openLane a - 10)]
  have hrs2 : atX.regions g2 = frameReg m0 openFrame 16 :: [] := rfl
  refine built_go E B2 [] (fun _ hb ↦ (nomatch hb)) wX hrs2 trivial .nil (hpc2.trans hl.2.2.2) rfl ⟨r14, r12, r15, rbx, rbp, trivial⟩ trivial trivial trivial trivial trivial ⟨trivial, trivial⟩ hr2 ⟨fun y hl hy hK ↦ ?_, trivial⟩
  have B3 := B2.leaf hK (fun _ hb ↦ (nomatch hb)) [] (by decide +kernel) (by decide +kernel) (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun _ h ↦ h)
  obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) [] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (fun _ h ↦ (nomatch h))
  have he : Eqs r.data.dmem y.data.dmem (ofr m0 5272) 24 := Eqs.ofFrame k2.frame (by decide +kernel) (by decide)
  exact .done _ (.inr ⟨hy, hl.2.2, σ3, own3, B3, ⟨q', cap', vec_keep_plain hvg he (k2.held.sub fun b hb ↦ List.mem_filter.mpr ⟨B2.ranges_nodup.2 b hb, rfl⟩) fun _ _ ↦ rangeAt_eqs, (he.mono (by decide)).usize u0, hlt⟩,
    go_reg hl .r14 (.var 18) (by decide +kernel) rfl, go_reg hl .r12 (.var 19) (by decide +kernel) rfl, go_reg hl .r15 (.var 20) (by decide +kernel) rfl, go_reg hl .rbx (.var 21) (by decide +kernel) rfl, go_reg hl .rbp (.var 22) (by decide +kernel) rfl⟩)

/-- **The range is written**, from directive 3016 to the next claim at 3033 or to 2997. -/
theorem range_write (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hsz : (openClaims a).1.size = a.rest.length * blocks a) (hc : c < a.rest.length) (h : Push' σ' own c gp st.data)
    (hpc : st.pc = Host.addrOf (k + 3016)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ ((z.pc = Host.addrOf (k + 2997) ∧ Ranged' σ' own z.data) ∨ (z.pc = Host.addrOf (k + 3033) ∧ Range' σ' own (c + 1) gp z.data))) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have hm : maxStackedClaims = 512 := rfl
  have hbl := blocks_le (a := a) (Blocks.stack_facts E.pre).2.1
  have hbp := blocks_pos a
  have B := h.built
  obtain ⟨rp, cap, hv, c0, hroom⟩ := h.room
  have hlt : (a.rest.length - (c + 1)) * blocks a ≤ 511 * 2 ^ 20 := Nat.mul_le_mul (by omega) hbl
  have hlo : (rangeOf (openClaims a).1 (blocks a) c).1 ≤ blocks a := by
    unfold rangeOf
    simp only
    cases hf : (List.range (blocks a)).find? fun h ↦ (openClaims a).1.getD (c * blocks a + h) 0 != 0 with
    | none => simp
    | some d =>
      have := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      simp only [Option.getD_some]
      omega
  have hhi : (rangeOf (openClaims a).1 (blocks a) c).2 ≤ blocks a := Nat.min_le_right _ _
  generalize hrg : rangeOf (openClaims a).1 (blocks a) c = rg at hlo hhi
  have h12 := h.r12
  have h15 := h.r15
  rw [hrg] at h12 h15
  obtain ⟨-, c3, -, -, -, -, -⟩ := id hv
  have hV : vecBlock st.data.dmem (ofr m0 5272) 16 = [(rp, 16 * cap)] := by
    unfold vecBlock
    rw [usize_word c0, usize_word c3, ofNat_toNat', ite_eq_right (by omega)]
  have hqo : (rp, 16 * cap) ∈ own := B.ranges_nodup.2 _ (hV ▸ List.mem_cons_self)
  have hs := clr_own E (kept_clr E.home (by omega) B.mid.kept) hqo (o := 16 * c) (n := 16) (by simp only; omega) (by decide)
  have w1 := wordAt_of_usizeAt c3
  rw [ofr_off] at w1
  let g := ghosts m0 openFrame [BitVec.ofNat 64 c, BitVec.ofNat 64 rg.1, BitVec.ofNat 64 rg.2, off gp (24 * ((c + 1) * blocks a)) - 8#64, BitVec.ofNat 64 (openLane a - 10), rp, off rp (16 * c), off gp (24 * (c * blocks a) + 16), BitVec.ofNat 64 (24 * blocks a),
    BitVec.ofNat 64 (blocks a), BitVec.ofNat 64 ((a.rest.length - (c + 1)) * blocks a), a.stackVec]
  have hrs : atW.regions g = frameReg m0 openFrame 16 :: [(off rp (16 * c), 16)] := rfl
  have up : ∀ x : Nat, BinOp.add.apply .W64 (BitVec.ofNat 64 (24 * blocks a)) (off gp x) = off gp (x + 24 * blocks a) := fun x ↦ by rw [addW, BitVec.add_comm, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst : ∀ z cs stp, (⟨cs, wW.S0, stp⟩ : Leaf).Holds (atW.envAt k g st.data) k z → LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [(rp, 16 * cap)] atW g ⟨cs, wW.S0, stp⟩ st.data z.data →
      Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [] (rangeTerms a (c + 1)) (openClaims a).2.1.toList ((5256, gp.toNat) :: rangeWords a pw) z.data ∧ reg z.data .r15 = a.stackVec ∧ reg z.data .rbp = BitVec.ofNat 64 (openLane a - 10) := fun z cs stp hl hK ↦ by
    have u0 := usizeAt_of_wordAt (go_word' hl (r := 1) (o := 0) rfl (.var 19) (by dsimp only; decide +kernel) rfl) (BitVec.isLt _)
    have u1 := usizeAt_of_wordAt (go_word' hl (r := 1) (o := 8) rfl (.var 20) (by dsimp only; decide +kernel) rfl) (BitVec.isLt _)
    have e1 : (BitVec.ofNat 64 rg.1).toNat = rg.1 := natW (by omega)
    have e2 : (BitVec.ofNat 64 rg.2).toNat = rg.2 := natW (by omega)
    have u0 : UsizeAt z.data.dmem (off (off rp (16 * c)) 0) (BitVec.ofNat 64 rg.1).toNat := u0
    have u1 : UsizeAt z.data.dmem (off (off rp (16 * c)) 8) (BitVec.ofNat 64 rg.2).toNat := u1
    rw [e1, off_zero] at u0
    rw [e2] at u1
    have hlen := usizeAt_of_wordAt (go_word hrs hl 5288 (.bin .add .W64 (.var 18) (.lit 1)) (n := c + 1) (by dsimp only; decide +kernel) (by
      show (BinOp.add.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 1)).toNat = _
      rw [addW, ← BitVec.ofNat_add, natW (by omega)])) (by omega)
    have hl0 := ranges_len a c
    have B2 := B.push_range (q := rp) (cap := cap) (r := rg) (more' := (5256, gp.toNat) :: rangeWords a pw) E hv c0 (by omega) hK (by rw [hl0]; rfl) (by dsimp only; decide +kernel) (by dsimp only; decide +kernel) (by rw [hl0]; exact hlen) (by rw [hl0]; exact ⟨u0, u1⟩) rfl
      (fun w hw ↦ by
        simp only [List.mem_cons] at hw ⊢
        tauto)
    have et : { rangeTerms a c with ranges := (rangeTerms a c).ranges ++ [rg] } = rangeTerms a (c + 1) := by
      unfold rangeTerms
      rw [List.range_succ, List.map_append, List.map_singleton, hrg]
    exact ⟨et ▸ B2, go_reg hl .r15 (.var 29) (by dsimp only; decide +kernel) rfl, go_reg hl .rbp (.var 22) (by dsimp only; decide +kernel) rfl⟩
  have hcond : (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 (blocks a)) (BitVec.ofNat 64 ((a.rest.length - (c + 1)) * blocks a)) && !CmpOp.eq.apply .W64 (BitVec.ofNat 64 (blocks a)) (BitVec.ofNat 64 ((a.rest.length - (c + 1)) * blocks a))) =
      decide (c + 1 = a.rest.length) := by
    rw [ultN (by omega) (by omega), eqN (by omega) (by omega), ← decide_not, ← decide_not, ← Bool.decide_and]
    refine decide_eq_decide.mpr ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_contra hx
      have := Nat.le_mul_of_pos_left (blocks a) (show 0 < a.rest.length - (c + 1) by omega)
      omega
    · rw [show a.rest.length - (c + 1) = 0 by omega, Nat.zero_mul]
      omega
  refine built_go E B [(rp, 16 * cap)] (fun b hb ↦ List.mem_singleton.mp hb ▸ hqo) wW hrs ⟨hs, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨h.r14, h12, h15, h.rbx, h.rbp, trivial⟩
    ⟨word_in (n := 16) (o := 5280) w1 rfl, word_in (n := 16) (B.word (o := 32) (v := (off gp (24 * (c * blocks a) + 16)).toNat) (by simp)) rfl, word_in (n := 16) (B.word (o := 128) (v := 24 * blocks a) (by simp [rangeWords])) (natW (by omega)),
      word_in (n := 16) (B.word (o := 24) (v := blocks a) (by simp [rangeWords])) (natW (by omega)), word_in (n := 16) (B.word (o := 56) (v := (a.rest.length - (c + 1)) * blocks a) (by simp)) (natW (by omega)),
      word_in (n := 16) (B.late (o := 16) (v := a.stackVec.toNat) (by simp [openLate])) rfl, trivial⟩
    trivial ⟨?_, trivial⟩ trivial trivial ⟨trivial, trivial, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, fun z hl hz hK ↦ ?_, trivial⟩
  · show BinOp.add.apply .W64 rp (BinOp.shl.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 4)) = off rp (16 * c) + BitVec.ofInt 64 0
    rw [int0, addW, shl_lit _ (by decide), Nat.mul_comm c]
    rfl
  · have hx := of_decide_eq_true (hcond.symm.trans hl.2.1.1)
    obtain ⟨B2, r15, rbp⟩ := hst z _ _ hl hK
    rw [hx] at B2
    exact .done _ ⟨hz, .inl ⟨hl.2.2, B2.sub fun w hw ↦ by
      simp only [rangeWords, List.mem_cons] at hw ⊢
      tauto, hsz, r15, rbp⟩⟩
  · have hx := of_decide_eq_false (hcond.symm.trans hl.2.1.1)
    obtain ⟨B2, r15, rbp⟩ := hst z _ _ hl hK
    refine .done _ ⟨hz, .inr ⟨hl.2.2, B2, hsz, by omega, go_reg hl .rdi (.bin .add .W64 (.var 26) (.var 25)) (by dsimp only; decide +kernel) ?_, go_reg hl .rsi (.var 27) (by dsimp only; decide +kernel) rfl,
      go_reg hl .r8 (.var 28) (by dsimp only; decide +kernel) rfl, go_reg hl .rbx (.bin .add .W64 (.var 26) (.var 21)) (by dsimp only; decide +kernel) ?_, rbp⟩⟩
    · refine (up _).trans (congrArg (off gp) ?_)
      have h : (c + 1) * blocks a = c * blocks a + blocks a := Nat.succ_mul _ _
      omega
    · show BinOp.add.apply .W64 (BitVec.ofNat 64 (24 * blocks a)) (off gp (24 * ((c + 1) * blocks a)) - 8#64) = _
      have h1 := up (24 * ((c + 1) * blocks a))
      rw [addW] at h1 ⊢
      rw [BitVec.sub_eq_add_neg, ← BitVec.add_assoc, h1, ← BitVec.sub_eq_add_neg, show 24 * ((c + 1 + 1) * blocks a) = 24 * ((c + 1) * blocks a) + 24 * blocks a by rw [Nat.succ_mul (c + 1)]; omega]

/-- **The loop starts**, from directive 2986: the first claim at 3033, or no claim and 2997. -/
theorem ranges_enter (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (h : AtClaims rt S σ T pool wp tb cell sc a m0 σ' own st.data lines e pt pw ct cw) (hpc : st.pc = Host.addrOf (k + 2986))
    (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ ((z.pc = Host.addrOf (k + 2997) ∧ Ranged' σ' own z.data) ∨ (z.pc = Host.addrOf (k + 3033) ∧ ∃ gp, Range' σ' own 0 gp z.data))) st := by
  have hm : maxStackedClaims = 512 := rfl
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have hbl := blocks_le (a := a) b2
  have hbp := blocks_pos a
  have hlane : openLane a = a.μ - 6 := rfl
  have hsz : (openClaims a).1.size = a.rest.length * blocks a := by
    have := (Claims.after_sizes (a := a) b1 (Nat.le_refl _)).gamma
    rwa [Claims.claimsAfter_all] at this
  have hlt : a.rest.length * blocks a ≤ 511 * 2 ^ 20 := Nat.mul_le_mul (by omega) hbl
  obtain ⟨gp, hgp⟩ : ∃ p, reg st.data .rdi = p := ⟨_, rfl⟩
  have B0 : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [] (rangeTerms a 0) (openClaims a).2.1.toList (varWords a ++ (midWords a pw).drop 2) st.data := built_of_mid h.mid rfl rfl h.terms h.lanes
  have B := B0.add (o := 5256) (v := gp.toNat) (hgp ▸ h.rdi)
  have rbp : reg st.data .rbp = BitVec.ofNat 64 (openLane a - 10) := by rw [← ofW (reg st.data .rbp), h.rbp]; rfl
  have rax : reg st.data .rax = BitVec.ofNat 64 (a.rest.length * blocks a) := by rw [← ofW (reg st.data .rax), h.rax, hsz]
  let g := ghosts m0 openFrame [BitVec.ofNat 64 (openLane a - 10), gp, BitVec.ofNat 64 (a.rest.length * blocks a)]
  have hrs : atS.regions g = frameReg m0 openFrame 16 :: [] := rfl
  have hb63 : openLane a - 10 < 64 := by omega
  have eb : BinOp.and.apply .W32 (BitVec.ofNat 64 (openLane a - 10)) (BitVec.ofNat 64 63) = BitVec.ofNat 64 (openLane a - 10) := (and63 ⟨_, hb63⟩).1
  have eN : BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (BinOp.and.apply .W32 (BitVec.ofNat 64 (openLane a - 10)) (BitVec.ofNat 64 63)) = BitVec.ofNat 64 (blocks a) := by rw [eb, shl_lit _ hb63, Nat.one_mul]; rfl
  have eR : BinOp.and.apply .W64 (UnOp.neg.apply .W64 (BitVec.ofNat 64 (blocks a))) (BitVec.ofNat 64 (a.rest.length * blocks a)) = BitVec.ofNat 64 (a.rest.length * blocks a) := neg_and _ hb63
  have e24 : BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 (blocks a)) (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 (blocks a)) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (24 * blocks a) := by
    rw [mulW, mulW, addW, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, show blocks a * 8 + blocks a * 8 * 2 = 24 * blocks a by omega]
  let N : Sym := .bin .shl .W64 (.lit 1) (.bin .and .W32 (.var 18) (.lit 63))
  let R : Sym := .bin .and .W64 (.un .neg .W64 N) (.var 20)
  let N24 : Sym := .bin .add .W64 (.bin .mul .W64 N (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 N (.lit 8)) (.lit 2))
  have vN : N.eval (atS.envAt k g st.data) = BitVec.ofNat 64 (blocks a) := eN
  have vR : R.eval (atS.envAt k g st.data) = BitVec.ofNat 64 (a.rest.length * blocks a) := (congrArg (fun x ↦ BinOp.and.apply .W64 (UnOp.neg.apply .W64 x) (BitVec.ofNat 64 (a.rest.length * blocks a))) eN).trans eR
  have v24 : N24.eval (atS.envAt k g st.data) = BitVec.ofNat 64 (24 * blocks a) :=
    (congrArg (fun x ↦ BinOp.add.apply .W64 (BinOp.mul.apply .W64 x (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 x (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))) eN).trans e24
  have hcond : (CmpOp.ult.apply .W64 (N.eval (atS.envAt k g st.data)) (R.eval (atS.envAt k g st.data)) || CmpOp.eq.apply .W64 (N.eval (atS.envAt k g st.data)) (R.eval (atS.envAt k g st.data))) = decide (a.rest.length ≠ 0) := by
    rw [vN, vR, ultN (by omega) (by omega), eqN (by omega) (by omega), ← Bool.decide_or]
    refine decide_eq_decide.mpr ⟨fun h hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [hx, Nat.zero_mul] at h
      omega
    · have := Nat.le_mul_of_pos_left (blocks a) (Nat.pos_of_ne_zero hx)
      omega
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wS hrs trivial .nil hpc rfl ⟨rbp, hgp, rax, trivial⟩ trivial trivial trivial trivial trivial ⟨trivial, trivial, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, fun z hl hz hK ↦ ?_, trivial⟩
  · have h0 := of_decide_eq_true (hcond.symm.trans hl.2.1.1)
    have B2 := B.leaf (more' := (5256, gp.toNat) :: (varWords a ++ (midWords a pw).drop 2)) hK (fun _ hb ↦ (nomatch hb)) [(0, 32, 40), (0, 72, 80), (0, 136, 144)] (by decide +kernel) (by decide +kernel) (frame_writes (by decide +kernel)) (by decide +kernel) rfl (fun _ h ↦ h)
    have w24 := go_word hrs hl 24 N (n := blocks a) (by decide +kernel) ((congrArg _ vN).trans (natW (by omega)))
    have w64 := go_word hrs hl 64 (.var 18) (n := openLane a - 10) (by decide +kernel) (natW (by omega))
    have w128 := go_word hrs hl 128 N24 (n := 24 * blocks a) (by decide +kernel) ((congrArg _ v24).trans (natW (by omega)))
    refine .done _ ⟨hz, .inr ⟨hl.2.2, gp, (((B2.add w128).add w64).add w24).sub fun w hw ↦ by
      simp only [rangeWords, List.mem_cons] at hw ⊢
      tauto, hsz, by omega, go_reg hl .rdi (.bin .add .W64 (.lit 16) (.var 19)) (by decide +kernel) ?_, go_reg hl .rsi N (by decide +kernel) vN, go_reg hl .r8 R (by decide +kernel) (vR.trans (by rw [Nat.sub_zero])),
      go_reg hl .rbx (.bin .add .W64 (.lit 18446744073709551608) (.bin .add .W64 (.var 19) N24)) (by decide +kernel) ?_, go_reg hl .rbp (.bin .and .W32 (.var 18) (.lit 63)) (by decide +kernel) eb⟩⟩
    · show BinOp.add.apply .W64 (BitVec.ofNat 64 16) gp = _
      rw [addW, BitVec.add_comm, Nat.zero_mul]
    · show BinOp.add.apply .W64 (BitVec.ofNat 64 18446744073709551608) (BinOp.add.apply .W64 gp (N24.eval (atS.envAt k g st.data))) = _
      rw [v24, addW, addW, BitVec.add_comm, BitVec.sub_eq_add_neg, Nat.zero_add, Nat.one_mul]
      rfl
  · have h0 : a.rest.length = 0 := by
      have := of_decide_eq_false (hcond.symm.trans hl.2.1.1)
      omega
    have B2 := B.leaf (more' := varWords a ++ (midWords a pw).drop 2) hK (fun _ hb ↦ (nomatch hb)) [(0, 32, 40), (0, 72, 80)] (by decide +kernel) (by decide +kernel) (frame_writes (by decide +kernel)) (by decide +kernel) rfl (fun _ h ↦ List.mem_cons_of_mem _ h)
    obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) [(0, 32, 40), (0, 72, 80)] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (frame_writes (by decide +kernel))
    have w24 := go_word hrs hl 24 N (n := blocks a) (by decide +kernel) ((congrArg _ vN).trans (natW (by omega)))
    have w64 := go_word hrs hl 64 (.var 18) (n := openLane a - 10) (by decide +kernel) (natW (by omega))
    exact .done _ ⟨hz, .inl ⟨hl.2.2, h0 ▸ (B2.add w64).add w24, hsz, go_reg hl .r15 (.reg .r15) (by decide +kernel) h.r15, go_reg hl .rbp (.bin .and .W32 (.var 18) (.lit 63)) (by decide +kernel) eb⟩⟩

/-- **Each claim has its range**, from directive 2986 to 2997. -/
theorem ranges_all (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hg : GrowOneAbortFor ProverX64V3Clmul.Std.RawVecGrowOne3.entryLabel 16 8 rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims)
    (h : AtClaims rt S σ T pool wp tb cell sc a m0 σ' own st.data lines e pt pw ct cw) (hpc : st.pc = Host.addrOf (k + 2986)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2997) ∧ ∃ σ2 own2, Ranged' σ2 own2 z.data)) st := by
  have loop : ∀ l c gp σ' own, a.rest.length - c = l → ∀ y, Reaches s0 y → y.pc = Host.addrOf (k + 3033) → Range' σ' own c gp y.data →
      Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2997) ∧ ∃ σ2 own2, Ranged' σ2 own2 z.data)) y := fun l ↦ by
    induction l with
    | zero => exact fun c _ _ _ h1 _ _ _ h ↦ absurd h.count (by omega)
    | succ l ih =>
      intro c gp σ' own h1 y hy hpy h
      have hc := h.count
      refine (range_known E hn h hpy hy).bind fun z ⟨r1, p1, h1, n, hn1, h2, h3, h4⟩ ↦ ?_
      refine (range_room (calls := calls) E hg hSr hn h1 hn1 h2 h3 h4 p1 r1).bind fun z hz ↦ ?_
      rcases hz with hz | ⟨r2, p2, σ2, own2, h5⟩
      · exact .done _ (.inl hz)
      refine (range_write E hn h.size hc h5 p2 r2).bind fun z ⟨r3, hx⟩ ↦ ?_
      rcases hx with ⟨p3, h6⟩ | ⟨p3, h6⟩
      · exact .done _ (.inr ⟨r3, p3, σ2, own2, h6⟩)
      · exact ih (c + 1) gp σ2 own2 (by omega) z r3 p3 h6
  refine (ranges_enter E hn h hpc hr).bind fun z ⟨r1, hx⟩ ↦ ?_
  rcases hx with ⟨p1, h1⟩ | ⟨p1, gp, h1⟩
  · exact .done _ (.inr ⟨r1, p1, σ', own, h1⟩)
  · exact loop _ 0 gp σ' own rfl z r1 p1 h1

end

#guard_axioms ranges_all

end ProverAsm.Whir.Open.Active
