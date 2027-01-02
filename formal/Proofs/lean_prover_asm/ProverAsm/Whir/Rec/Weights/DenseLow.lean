module

public import ProverAsm.Whir.Rec.Weights.DenseRoomCalls
public import ProverAsm.Whir.Rec.Weights.DenseRoomWalks
import all ProverAsm.Whir.Rec.Weights.DenseRoomWalks
import ProverAsm.Whir.Rec.Weights.FoldRow
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The dense expansion of the queries: the room of the low tensors (x86-64)

`room_low`: from directive 4743 the code allocates and zeroes the low tensors' buffer, `2^(μ/2)` words for each of the queries' places (directive 4797), or it ends at the refused allocation.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverX64V3Clmul.Whir.Open
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the low tensors' room writes. -/
def lowL : List (Nat × Nat) := [(16, 24), (160, 168), (456, 464), (552, 560), (1880, 1888)]

/-- The words of the low tensors' buffer. -/
def lowN (mu q : Nat) : Nat := padOf q * 2 ^ (mu / 2)

end

public section

theorem site_low : (4772, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel

theorem half_pow {mu : Nat} (h : mu < 31) : 0 < 2 ^ (mu / 2) ∧ 2 ^ (mu / 2) ≤ 32768 := ⟨Nat.two_pow_pos _, Nat.pow_le_pow_right (n := 2) (by decide) (show mu / 2 ≤ 15 by omega)⟩

theorem lowN_le {mu q : Nat} (h : mu < 31) (h0 : 0 < q) (hq : q ≤ 1000) : 0 < lowN mu q ∧ lowN mu q ≤ 1000 * 32768 :=
  ⟨Nat.mul_pos (by have := pad_le h0 hq; omega) (half_pow h).1, Nat.mul_le_mul (pad_le h0 hq).2 (half_pow h).2⟩

variable [Host] {rt : Runtime} {S Sr Sm : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState}

theorem add_assoc64 (x y z : BitVec 64) : BinOp.apply .add .W64 (BinOp.apply .add .W64 x y) z = x + BinOp.apply .add .W64 y z := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_assoc]

theorem extra_nil (m : MachineData) : Extra S m0 m [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩

set_option maxHeartbeats 800000 in
/-- **The low tensors' room.** -/
theorem room_low (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hms : MemsetSpec rt Sm) (hSr : Sr + (recFrame + 8) ≤ S) (hSm : Sm + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0)
    (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) {mu q : Nat} (hmu : mu < 31)
    (hq0 : 0 < q) (hq : q ≤ 1000) (w168 : FrWord m0 168 q st.data) (w600 : FrWord m0 600 mu st.data) (r15 : reg st.data .r15 = BitVec.ofNat 64 mu) (r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ 63))
    (hpc : st.pc = Host.addrOf (k + 4743)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' lp, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ'' lines' ((lp, 8 * lowN mu q) :: own) lowL st'.data → st'.pc = Host.addrOf (k + 4797) →
      reg st'.data .rbp = BitVec.ofNat 64 (lowN mu q) → reg st'.data .r14 = lp → reg st'.data .r13 = BitVec.ofNat 64 (lowN mu q) → reg st'.data .r15 = BitVec.ofNat 64 (mu / 2) →
      FrWord m0 16 (2 ^ 63 - 8) st'.data → FrWord m0 160 mu st'.data → FrWord m0 456 (padOf q) st'.data → FrWord m0 552 (mu / 2) st'.data → lp ≠ 0 → lp.toNat % 8 = 0 → Has (lowN mu q) (fun _ ↦ 0) lp st'.data →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  obtain ⟨hP0, hPm⟩ := lowN_le hmu hq0 hq
  obtain ⟨P, hP⟩ : ∃ P, P = lowN mu q := ⟨_, rfl⟩
  rw [← hP] at hP0 hPm
  let gB := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 mu, BitVec.ofNat 64 q, BitVec.ofNat 64 (2 ^ 63)]
  have hAB : WideAt m0 recFrame [] atB gB := rfl
  have ep := pad_word q (by omega)
  have eh := half_word mu hmu
  have eP : BinOp.apply .shl .W64 (if CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 q) 7#64) 0#64 then BitVec.ofNat 64 q
      else BinOp.apply .add .W64 8#64 (BinOp.apply .and .W64 576460752303423480#64 (BitVec.ofNat 64 q))) (BinOp.apply .shr .W64 (BitVec.ofNat 64 mu) 1#64) = BitVec.ofNat 64 P := by rw [ep, eh, shl_nat _ (by omega), hP]; rfl
  have eP8 := congrArg (fun x ↦ BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)) eP
  rw [mulN] at eP8
  have eR : BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 63)) 18446744073709551608#64 = BitVec.ofNat 64 (2 ^ 63 - 8) := by decide
  refine seg_walk H hS hp hk wB hAB (extra_nil _) hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, rfl, trivial⟩ hr ⟨fun s1 hl1 _ ↦ ?_, fun s1 hl1 _ ↦ ?_, fun s1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [atB, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr r15)
    · exact .inr (.inr r12)
  · simp only [atB, List.mem_cons, List.not_mem_nil, or_false] at hw'
    subst hw'
    exact ⟨rfl, .inl ⟨rfl, by decide, word_nat w168⟩⟩
  · exact (no_over hl1.2.1.1 (no_above eP8 eR (by omega) (by decide)) (no_above (y := 2305843009213693951) eP rfl (by omega) (by decide))).elim
  · have h := congrArg BitVec.toNat (eP8.symm.trans ((and_same _).symm.trans ((is_eq hl1.2.1.1).mpr rfl)))
    rw [nat64 (by omega)] at h
    exact absurd (show P * 8 = 0 from h) (by omega)
  obtain ⟨hM1, -⟩ := seg_leaf (own1 := own) H hAr hS hk hAB (extra_nil _) (fun _ h ↦ h) hl1 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8), (0, 24, 32), (0, 168, 176), (0, 464, 472), (0, 560, 568), (0, 1888, 1896)])
    (by decide +kernel) fun p hp' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
  have hM1 := hM1.norm (L' := lowL) (by decide)
  have g1 : ∀ {o : Nat} {v : Sym} {x : Nat}, x < 2 ^ 64 → hasWord atB wB.S2 0 (o + 8) v = true → v.eval (atB.envAt k gB st.data) = BitVec.ofNat 64 x → FrWord m0 o x s1.data := fun hx h e ↦ by
    have := wide_fr hAB hl1 h
    rwa [e, nat64 hx] at this
  have f16 : FrWord m0 16 (2 ^ 63 - 8) s1.data := g1 (by decide) (v := .bin .add .W64 (.var 20) (.lit 18446744073709551608)) (by decide +kernel) eR
  have f160 : FrWord m0 160 mu s1.data := g1 (by omega) (v := .var 18) (by decide +kernel) rfl
  have f456 : FrWord m0 456 (padOf q) s1.data :=
    g1 (by have := pad_le hq0 hq; omega) (v := .ite (.cmp .eq .W8 (.bin .and .W8 (.var 19) (.lit 7)) (.lit 0)) (.var 19) (.bin .add .W64 (.lit 8) (.bin .and .W64 (.lit 576460752303423480) (.var 19)))) (by decide +kernel) ep
  have f552 : FrWord m0 552 (mu / 2) s1.data := g1 (by omega) (v := .bin .shr .W64 (.var 18) (.lit 1)) (by decide +kernel) eh
  have f600 : FrWord m0 600 mu s1.data := hM1.word w600 (by decide) (by decide)
  have rg1 : ∀ r {v : Sym}, wB.S2.reg r = some v → reg s1.data r = v.eval (atB.envAt k gB st.data) := fun r v h ↦ hl1.1.regs r v h
  have hdi1 : reg s1.data .rdi = BitVec.ofNat 64 (P * 8) := (rg1 .rdi rfl).trans eP8
  refine alloc_mid halloc H hAr hSr site_low (Mid.start hM1.kept) hl1.2.2.1 hl1.2.2.2 hr1 (n := 8 * P) (by omega) (by rw [hdi1, nat64 (by omega), Nat.mul_comm]) (rg1 .rsi (v := .lit 8) rfl) (fun s2 σ2 hM2 hpc2 h0 hR hsv2 hr2 hstop ↦ ?_)
    fun s2 σ2 hM2 hpc2 h0 h8 hno2 hsv2 hr2 ↦ ?_
  all_goals
    obtain ⟨hEg, hgw⟩ := got_region H hM2.kept (l := "memset") (by decide)
    let gL := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "memset", reg s2.data .rax, BitVec.ofNat 64 (P * 8), BitVec.ofNat 64 P]
    have hAL : WideAt m0 recFrame [(gotAddr "memset", 8)] atLo gL := rfl
    refine seg_walk H hS hp hM2.kept wLo hAL hEg hpc2 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, rfl, trivial, trivial⟩ (.refl s2) ⟨fun s3 hl3 hr3 ↦ ?_, fun s3 hl3 hr3 ↦ ?_, fun s3 hl3 hr3 ↦ ?_, trivial⟩
    · simp only [atLo, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr rfl)
      · exact .inr (.inr ((hsv2 .rbx rfl).trans ((rg1 .rbx rfl).trans eP8)))
      · exact .inr (.inr ((hsv2 .r13 rfl).trans ((rg1 .r13 rfl).trans eP)))
    · simp only [atLo, List.mem_cons, List.not_mem_nil, or_false] at hw'
      subst hw'
      exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hgw⟩⟩
    · obtain rfl := List.mem_singleton.mp hp'
      exact ⟨0, _, rfl, rfl, rfl⟩
  · exact (rax_not hl3.2.1.2.1 h0).elim
  · exact (rax_not hl3.2.1.2.1 h0).elim
  · -- The allocation was refused.
    obtain ⟨hM3, -⟩ := seg_leaf (own1 := own) H hAr hS hM2.kept hAL hEg (fun _ h ↦ h) hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
    refine refused_at H hS hp hM3.kept wX1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun p hp' ↦ ?_) rfl hl3.2.2 hr3 (by assumption) fun st' h1 h2 ↦ stop _ (hstop st' h1 h2)
    simp only [atX1, List.mem_cons, List.not_mem_nil, or_false] at hp'
    exact hp'.imp_right fun h ↦ ⟨8, by rw [h], by rw [h]; exact (hl3.1.regs .r12 (.reg .r12) rfl).trans ((hsv2 .r12 rfl).trans (rg1 .r12 (v := .lit 8) rfl))⟩
  · have h := congrArg BitVec.toNat ((and_same (BitVec.ofNat 64 P)).symm.trans ((is_eq hl3.2.1.1).mpr rfl))
    rw [nat64 (by omega)] at h
    exact absurd h (Nat.pos_iff_ne_zero.mp hP0)
  swap
  · exact (h0 (rax_is hl3.2.1.1)).elim
  -- `memset`.
  set lp := reg s2.data .rax with hlp
  have hc2 : (lp, 8 * P) ∈ (lp, 8 * P) :: own := List.mem_cons_self
  obtain ⟨hM3, -⟩ := seg_leaf H hAr hS hM2.kept hAL hEg hM2.sub hl3 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) fun p hp' ↦ by
    obtain rfl := List.mem_singleton.mp hp'
    exact .inl ⟨rfl, by decide⟩
  have hM3 := (hM2.trans_keep hM3).norm (L' := []) (by decide)
  have rg3 : ∀ r {v : Sym}, wLo.S1.reg r = some v → reg s3.data r = v.eval (atLo.envAt k gL s2.data) := fun r v h ↦ hl3.1.regs r v h
  have e8 : BinOp.apply .add .W64 (BitVec.ofNat 64 (P * 8)) 18446744073709551608#64 = BitVec.ofNat 64 (8 * P - 8) := by
    rw [ProverAsm.Commit.X64.Keep.add_nat]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
  have hdx3 : reg s3.data .rdx = BitVec.ofNat 64 (8 * P - 8) := (rg3 .rdx rfl).trans e8
  refine memset_mid hms H hAr hSm hM3 hc2 hno2 (n := 8 * P - 8) (by show 8 * P - 8 ≤ 8 * P; omega) hl3.2.2.1 (hr2.trans hr3) (rg3 .rdi (v := .var 19) rfl) (rg3 .rsi (v := .lit 0) rfl)
    (by rw [hdx3, nat64 (by omega)]) fun s4 hM4 hpc4 hsv4 hz4 hr4 ↦ ?_
  have hpc4 := hpc4.trans hl3.2.2.2
  -- The last word.
  have hEz := extra_one H hM4.kept hc2 (o := 8 * P - 8) (n := 8) (by decide) (by show 8 * P - 8 + 8 ≤ 8 * P; omega)
  let gZ := gv s4.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, lp, BitVec.ofNat 64 (P * 8), BitVec.ofNat 64 P, off lp (8 * P - 8), BitVec.ofNat 64 mu, BitVec.ofNat 64 (mu / 2)]
  have hAZ : WideAt m0 recFrame [(off lp (8 * P - 8), 8)] atLz gZ := rfl
  have cs4 : ∀ r, calleeSaved r = true → ∀ {v : Sym}, wLo.S1.reg r = some v → reg s4.data r = v.eval (atLo.envAt k gL s2.data) := fun r hr v h ↦ (hsv4 r hr).trans (rg3 r h)
  refine seg_walk H hS hp hM4.kept wLz hAZ hEz hpc4 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ hr4 ⟨fun s5 hl5 hr5 ↦ ?_, trivial⟩
  · simp only [atLz, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr (cs4 .r14 rfl (v := .var 19) rfl))
    · exact .inr (.inr (cs4 .rbx rfl (v := .var 20) rfl))
    · exact .inr (.inr (cs4 .r13 rfl (v := .var 21) rfl))
  · simp only [atLz, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (hM4.word f600 (by decide) (by decide))⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (hM4.word f552 (by decide) (by decide))⟩⟩
  · simp only [atLz, List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    refine ⟨0, _, rfl, rfl, ?_⟩
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 lp (BitVec.ofNat 64 (P * 8))) 18446744073709551608#64 = off lp (8 * P - 8) + BitVec.ofInt 64 0
    rw [add_assoc64, show BinOp.apply .add .W64 (BitVec.ofNat 64 (P * 8)) 18446744073709551608#64 = _ from e8, ofInt0]
  have hp1 := part H hM4.kept hc2 (o := 8 * P - 8) (n := 8) (by show 8 * P - 8 + 8 ≤ 8 * P; omega)
  have hlim : writesWithin wLz.S0 [(0, 168, 176), (1, 0, 8)] = true := by decide +kernel
  obtain ⟨hM5, -⟩ := seg_leaf H hAr hS hM4.kept hAZ hEz hM4.sub hl5 (f' := recFrame) (o := 8) rfl (by omega) hlim fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr ⟨0, _, rfl, rfl, Nat.le_refl _, _, hc2, hno2, hp1.2.2.1⟩
  obtain ⟨-, -, hw5⟩ := wide_leaf H hAr hM4.kept (by decide) hS hAZ hEz hl5 rfl (by omega : 8 + recFrame = recFrame + 8) hlim fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr ⟨0, _, rfl, rfl, Nat.le_refl _, fun q hq ↦ .inr ⟨_, hc2, hp1.2.2.1 q hq⟩⟩
  have hw5 : ∀ x, ¬ scratchRet m0 S x → ¬ InRange (off lp (8 * P - 8)) 8 x → s5.data.dmem.get? x = s4.data.dmem.get? x := fun x hx hn ↦ hw5 x hx fun p hp' i r e1 e2 hh ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact absurd e1 (by show ¬ (0 = i + 1); omega)
    · obtain rfl : i = 0 := by have : 1 = i + 1 := e1; omega
      obtain rfl : (off lp (8 * P - 8), 8) = r := Option.some.inj e2
      exact hn ((inRange_iff hp1.2.1).mpr (by simpa using hh))
  have hv := wide_word hAZ hl5 (i := 0) (o := 0) (v := .lit 0) (by decide +kernel) rfl
  rw [BitVec.add_zero] at hv
  have eo : 8 * P - 8 = 8 * (P - 1) := by omega
  have hz5 : Has P (fun _ ↦ 0) lp s5.data := by
    rw [eo] at hz4 hv hw5
    exact has_put H hM4.kept hc2 (w := P - 1) (Nat.le_refl _) hw5 (fun _ _ h ↦ h) (by omega) hv (has_zero hz4) (fun j hj hne ↦ ⟨by omega, rfl⟩) rfl
  have hM5 := (hM4.trans_keep hM5).norm (L' := [(160, 168)]) (by decide)
  have hMe := (hM1.trans hM5).norm (L' := lowL) (by decide)
  rw [← hP] at cont
  have rg5 : ∀ r {v : Sym}, wLz.S0.reg r = some v → reg s5.data r = v.eval (atLz.envAt k gZ s4.data) := fun r v h ↦ hl5.1.regs r v h
  refine cont s5 σ2 lp hMe hl5.2.2 ?_ (rg5 .r14 (v := .var 19) rfl) (rg5 .r13 (v := .var 21) rfl) (rg5 .r15 (v := .var 24) rfl) (hM5.word f16 (by decide) (by decide)) ?_ (hM5.word f456 (by decide) (by decide))
    (hM5.word f552 (by decide) (by decide)) h0 h8 hz5 hr5
  · exact (rg5 .rbp (v := .reg .rbp) rfl).trans (cs4 .rbp rfl (v := .var 21) rfl)
  · have := wide_fr hAZ hl5 (o := 160) (v := .var 23) (by decide +kernel)
    rwa [show ((Sym.var 23).eval (atLz.envAt k gZ s4.data)).toNat = mu from nat64 (by omega)] at this

#guard_axioms room_low

end

end ProverAsm.Whir.Rec.Weights
