module

public import ProverX64V3Clmul.Execute.ExecOnce.HeldStep
public import ProverX64V3Clmul.Execute.ExecOnce.Walks4
import all ProverX64V3Clmul.Execute.ExecOnce.Walks4
public import Elf.X64.Sym.ReplaceLow
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `execute_once` (x86-64): `hint_streams`' buffer (381 to 451)

After the dispatch, `Vec::with_capacity(hints)` for `hint_streams`' `K` ids of 4 bytes (`K` ghost 43, the
hints counted):

- `post_step`: 381 to 407. The capacity test (`4 K` above `2^63 - 4`, or `K >> 62` not `0`) is never taken:
  `handle_error` there (405) is dead, refuted from `4 K ≤ 2^63 - 4` (`hmFold_fits`, from
  `Compiled.Good.count`), not taken as an allocation failure's stop;
- `al4_step`: `K = 0` to 451 with the dangling `4`; else `malloc(4 K)`'s return (414);
- `hsRet_step`: null, `handle_error`'s stop; a block, to 451 with capacity `K`;
- `post_p451`: the three, from 381 to 451 (`PHs`) or an allocation failure's stop.

`hsBlk K p`: the buffer's block, none for `K = 0`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- `4 K` above `2^63 - 4`. -/
def capA : SBool :=
  .and (.not (.cmp .ult .W64 k4S (.lit 9223372036854775804)))
    (.not (.cmp .eq .W64 k4S (.lit 9223372036854775804)))

/-- `K >> 62`. -/
def capS : Sym := .bin .shr .W64 (.var 43) (.lit 62)

/-- `K >> 62` not `0`. -/
def capB : SBool := .not (.cmp .eq .W64 capS (.lit 0))

/-- **The capacity test at 401** passes: neither. -/
def capOk : SBool :=
  .cmp .eq .W8 (.bin .or .W8
    (.bin .merge .W8 (.lit 9223372036854775804) (.ite capA (.lit 1) (.lit 0)))
    (.bin .merge .W8 capS (.ite capB (.lit 1) (.lit 0)))) (.lit 0)

/-- **`hint_streams`' block**: `K` ids of 4 bytes at `p`, none for `K = 0`. -/
def hsBlk (K : Nat) (p : BitVec 64) : List Region := if K = 0 then [] else [(p, 4 * K)]

/-- **After `malloc(4 K)`** (414): its result (ghost 53), a block unless null. -/
structure PHsRet [Host] (c : Call) (g0 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop)
    (K : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  ghosts : ∀ j < 53, g j = g0 j
  nz : K ≠ 0
  null : g 53 = 0 → Host.refuses
  rt : g 53 ≠ 0 → ∃ σ', c.fr.RtNow σ' ((g 53, 4 * K) :: bl) d
  new : g 53 ≠ 0 → (g 53, 4 * K) ∉ bl
  mem : M d.dmem

/-- **At 451**: `hint_streams`' buffer (ghost 53), `4` for no hint, and its capacity `K` (ghost 54). -/
structure PHs [Host] (c : Call) (g0 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop)
    (K : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends PAft c g0 (hsBlk K (g 53) ++ bl) M g d where
  buf : K = 0 → g 53 = 4#64
  new : K ≠ 0 → (g 53, 4 * K) ∉ bl
  cap : g 54 = BitVec.ofNat 64 K

end

public section

theorem hsBlk_pos {K : Nat} (h : K ≠ 0) (p : BitVec 64) : hsBlk K p = [(p, 4 * K)] := by
  simp [hsBlk, h]

/-! ## The capacity test -/

section
variable [Host] {E : Env} {K : Nat}

theorem k4S_eval (h43 : E.vars 43 = BitVec.ofNat 64 K) : k4S.eval E = BitVec.ofNat 64 (4 * K) := by
  simp only [k4S, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [h43, ← BitVec.ofNat_mul, Nat.mul_comm]

theorem capS_eval (h43 : E.vars 43 = BitVec.ofNat 64 K) (hf : 4 * K ≤ 2 ^ 63 - 4) : capS.eval E = 0#64 := by
  simp only [capS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 62) = 62 from rfl, h43]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 K >>> 62).toNat = (0#64).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : K < 2 ^ 64), Nat.div_eq_of_lt (by omega)]
  rfl

theorem capA_eval (h43 : E.vars 43 = BitVec.ofNat 64 K) (hf : 4 * K ≤ 2 ^ 63 - 4) : capA.eval E = false := by
  show (!(low .W64 (k4S.eval E)).ult (low .W64 (BitVec.ofNat 64 9223372036854775804)) &&
    !(low .W64 (k4S.eval E) == low .W64 (BitVec.ofNat 64 9223372036854775804))) = false
  rw [low_W64, low_W64, k4S_eval h43]
  rcases Nat.lt_or_eq_of_le hf with h | h
  · have hlt : (BitVec.ofNat 64 (4 * K)).ult (BitVec.ofNat 64 9223372036854775804) = true := by
      simp only [BitVec.ult, decide_eq_true_eq]
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * K < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 9223372036854775804 < 2 ^ 64)]
      exact Nat.lt_of_lt_of_le h (by decide)
    rw [hlt]
    rfl
  · rw [h, show BitVec.ofNat 64 (2 ^ 63 - 4) = BitVec.ofNat 64 9223372036854775804 from rfl, beq_self_eq_true,
      Bool.not_true, Bool.and_false]

theorem capB_eval (h43 : E.vars 43 = BitVec.ofNat 64 K) (hf : 4 * K ≤ 2 ^ 63 - 4) : capB.eval E = false := by
  show (!(low .W64 (capS.eval E) == low .W64 (BitVec.ofNat 64 0))) = false
  rw [capS_eval h43 hf]
  rfl

/-- **The capacity test passes** for `4 K ≤ 2^63 - 4`. -/
theorem capOk_eval (h43 : E.vars 43 = BitVec.ofNat 64 K) (hf : 4 * K ≤ 2 ^ 63 - 4) :
    capOk.eval E = true := by
  have h1 := capA_eval h43 hf
  have h2 := capB_eval h43 hf
  simp only [capOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, h1, h2,
    setWidth_replaceLow]
  simp

end

/-! ## The steps -/

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop} {K : Nat}
  {g0 g : Nat → BitVec 64} {st : MachineState}

/-- **381's step**: the empty `Vec`s and `stream_of` set, to 407; the capacity's overflow (405) dead. -/
theorem post_step (hp : Placed code k) (he : Entry c) (h43 : g0 43 = BitVec.ofNat 64 K)
    (hf : 4 * K ≤ 2 ^ 63 - 4) (hM : HeldM c bl M) (hA : AtD k c D post (PAft c g0 bl M) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtD k c D al4 (PAft c g0 bl M) g' st') st := by
  have hP : PAft c g0 bl M g st.data := hA.p
  refine At2.walk hp hA wk381 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · have hpc' : st'.pc = Host.addrOf (k + al4.i) := hpc
    have hg : ∀ j < 53, gOf [] (post.envAt k g st.data) j = g j := fun j hj ↦
      gOf_below (n := 53) (fun q hq ↦ by cases hq) hj
    exact .done _ ⟨_, At2.next hA hm hpc' ok_post (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (frameAl_carry (A := post) (B := al4) (g := g) (d := st.data)
        (mA := []) (mB := []) rfl rfl (by rfl) (by rfl)
        fun q hq ↦ hA.m.bounds q.1 q.2 hq)
      (frame_covD (A := post) (B := al4) (mA := [(52, 32), (156, 16)]) (mB := [(52, 32), (156, 16)])
        rfl rfl rfl rfl (by rfl))
      (hP.leaf he (more := [(52, 32), (156, 16)]) rfl hA hM hm (edgeOk2_within ok_post) hg)⟩
  · have hv : (post.envAt k g st.data).vars 43 = BitVec.ofNat 64 K :=
      (hP.ghosts 43 (by decide)).trans h43
    have hc' : capOk.eval (post.envAt k g st.data) = false := hc.1
    exact absurd ((capOk_eval hv hf).symm.trans hc') (by decide)

/-- **407's step**: no hint, to 451 with the dangling buffer `4`; else `malloc(4 K)`'s return. -/
theorem al4_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hmal : MallocSpec c.rt c.S)
    (h43 : g0 43 = BitVec.ofNat 64 K) (hf : 4 * K ≤ 2 ^ 63 - 4) (hM : HeldM c bl M)
    (hA : AtD k c D al4 (PAft c g0 bl M) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtD k c D p451 (PHs c g0 bl M K) g' st') ∨
      ∃ g', AtD k c D hsRet (PHsRet c g0 bl M K) g' st') st := by
  have hP : PAft c g0 bl M g st.data := hA.p
  obtain ⟨hk1, hk0⟩ := ok_al4
  obtain ⟨hrsp, hrdi⟩ := call_al4_1
  have hrs : al4.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  have hv : (al4.envAt k g st.data).vars 43 = BitVec.ofNat 64 K := (hP.ghosts 43 (by decide)).trans h43
  have h4 := k4S_eval hv
  have hz := nzE (E := al4.envAt k g st.data) (x := k4S) h4 (by omega)
  refine At2.walk hp hA wk407 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no hint
    have h0 : 4 * K = 0 := of_decide_eq_true (hz.symm.trans hc.1)
    obtain rfl : K = 0 := by omega
    have hpc' : st'.pc = Host.addrOf (k + p451.i) := hpc
    have hg : ∀ j < 53, gOf [(53, .lit 4), (54, .lit 0)] (al4.envAt k g st.data) j = g j := fun j hj ↦
      gOf_below (n := 53) (by simp) hj
    exact .done _ (.inl ⟨_, At2.next hA hm hpc' hk0 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (frameAl_carry (A := al4) (B := p451) (g := g) (d := st.data)
        (mA := []) (mB := []) rfl rfl (by rfl) (by rfl)
        fun q hq ↦ hA.m.bounds q.1 q.2 hq)
      (frame_covD (A := al4) (B := p451) (mA := [(52, 32), (156, 16)]) (mB := [(52, 32), (156, 16)])
        rfl rfl rfl rfl (by rfl))
      { toPAft := hP.leaf he hrs hA hM hm (edgeOk2_within hk0) hg
        buf := fun _ ↦ rfl
        new := fun h ↦ absurd rfl h
        cap := rfl }⟩)
  · -- `malloc(4 K)`
    have hnz : 4 * K ≠ 0 := of_decide_eq_false (hz.symm.trans hc.1)
    obtain ⟨σ', hrt⟩ := hP.rt
    have hW := callOk2_within hk1
    have hkm : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
    have hb0 : (al4.envAt k g st.data).base 0 = c.fr.base := Env.base_eq (region0 hrs hA)
    have hrsp1 : rspOf st1.data = c.fr.base := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
      show (al4.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hrt1 : c.fr.RtNow σ' bl st1.data := rtNow_leaf hA hrt hm hW (frame_writes he hrs hA hrt)
    have hpre := he.ok.rtPre_call hrt1 hrsp1 hkm
    have hdf1 : st1.data.df = false := hm.df.trans hP.df
    have hdi : (reg st1.data .rdi).toNat = 4 * K := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi, h4, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have hmem1 : M st1.data.dmem := hM _ _ (fun _ ha ↦ held_leaf he hrs hA hm hW hrt ha) hP.mem
    refine (At2.call (B := hsRet) (P' := PHsRet c g0 bl M K) (H' := fun g a ↦ heap c g a ∨ D a) hA hm hpc
      (hmal σ') ⟨hpre, by rw [hdi]; omega, (by call_rule hdf1)⟩ rfl (σ := []) (res := [(.rax, 53)]) (resM := [])
      (p := 12) (lim := lim0) (clim := []) (cp := []) (Rc := c.fr.rtFoot σ' st1.data fun _ ↦ False)
      hk1 fun st2 hq ↦ ?_).mono fun _ h ↦ .inr ⟨_, h⟩
    obtain ⟨⟨σ'', hpost, hcase, hh⟩, hdf2⟩ := hq
    have hgk : ∀ j < 53, gC [] [(.rax, 53)] [] (al4.envAt k g st.data) st2.data j = g j := fun j hj ↦
      gC_gok [] [(.rax, 53)] [] (al4.envAt k g st.data) st2.data j (by
        have : j ≠ 53 := by omega
        simpa [exOf] using this)
    have hce := Fr.callEff_rt he.ok hrt1 hrsp1 hkm (G := fun _ ↦ False) (fun _ h ↦ h.elim) hpost
      (E := al4.envAt k g st.data) (B := hsRet)
      (g' := gC [] [(.rax, 53)] [] (al4.envAt k g st.data) st2.data) (p := 12) (clim := [])
      (fun r b n hr i hi ↦ (hm.kept_ro hA.wf) _ (hA.wf.mapped r b n hr i hi))
      (fun r b n hr i hi ↦ ⟨Fr.not_own_clean hrt1.own (rs2_clean he hl rfl rfl hA hr) hi,
        fun h ↦ (rs2_clean he hl rfl rfl hA hr).2.2 i hi (he.ok.scratch_out hrsp1 h), id⟩)
    refine ⟨hce, fun x hx ↦ (by cases hx), fresh2_none (B := hsRet) (p := 12) (by decide),
      fun q hq ↦ (by cases hq), ?_, fun a ha ↦ ?_, ?_⟩
    · exact frameAl_carry (A := al4) (B := hsRet) (g := g) (d := st.data)
        (mA := []) (mB := []) rfl rfl
        (hgk 17 (by decide)) rfl fun q hq ↦ hA.m.bounds q.1 q.2 hq
    · rw [List.append_nil] at ha
      exact (frame_covD (A := al4) (B := hsRet) (mA := [(52, 32), (156, 16)])
        (mB := [(52, 32), (156, 16)]) rfl rfl rfl rfl (hgk 17 (by decide)) a ha).elim .inl
          fun h ↦ .inr (.inl h)
    · have h53 : gC [] [(.rax, 53)] [] (al4.envAt k g st.data) st2.data 53 = reg st2.data .rax := rfl
      refine
        { df := hdf2
          ghosts := fun j hj ↦ (hgk j hj).trans (hP.ghosts j hj)
          nz := by omega
          null := fun h0 ↦ (hcase.resolve_right fun h ↦ h.1 h0).2.2
          rt := fun hne ↦ ?_
          new := fun hne hmem ↦ ?_
          mem := hM _ _ (fun _ ha ↦ held_call he hrt1 hrsp1 hkm hpost ha) hmem1 }
      · rw [h53] at hne ⊢
        rcases hcase with ⟨h0, -⟩ | ⟨-, hH, -, hlive⟩
        · exact absurd h0 hne
        · rw [hdi] at hH hlive
          exact ⟨σ'', Fr.RtNow.alloc he.ok hrt1 hkm hpost hH hlive hh⟩
      · rw [h53] at hne hmem
        rcases hcase with ⟨h0, -⟩ | ⟨-, -, -, hlive⟩
        · exact absurd h0 hne
        · -- the live blocks are apart, and a block is not apart from itself
          rw [hdi] at hlive
          have hd : ((reg st2.data .rax, 4 * K) :: σ'.live).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := by
            rw [← hlive]
            exact hpost.2.2.1.2.1
          have := (List.pairwise_cons.mp hd).1 _ ((hrt1.live _).mpr (.inl hmem))
          unfold Apart at this
          dsimp only at this
          omega

/-- **414's step**: null, `handle_error`'s stop; a block, to 451 with capacity `K`. -/
theorem hsRet_step (hp : Placed code k) (he : Entry c) (h43 : g0 43 = BitVec.ofNat 64 K) (hM : HeldM c bl M)
    (hA : AtD k c D hsRet (PHsRet c g0 bl M K) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtD k c D p451 (PHs c g0 bl M K) g' st') ∨
      AllocAbort st') st := by
  have hP : PHsRet c g0 bl M K g st.data := hA.p
  have hrs : hsRet.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  refine At2.walk hp hA wk414 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (.of_raw hpc.1 (by rw [show reg st'.data .rdi = 4#64 from hm.regs .rdi (.lit 4) (by decide +kernel)]; decide)
        (hP.null (of_decide_eq_true (zE.symm.trans hc.1))))), fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have h53 : g 53 ≠ 0 := fun h0 ↦ by
    have := zE.symm.trans hc.1
    exact absurd h0 (of_decide_eq_false this)
  have hpc' : st'.pc = Host.addrOf (k + p451.i) := hpc
  have hg : ∀ j < 53, gOf [(54, .var 43)] (hsRet.envAt k g st.data) j = g j := fun j hj ↦
    gOf_below (n := 53) (by simp) hj
  have hQ : PAft c g0 ((g 53, 4 * K) :: bl) M g st.data :=
    { df := hP.df
      ghosts := hP.ghosts
      rt := hP.rt h53
      mem := hP.mem }
  have hL := hQ.leaf he hrs hA (hM.mono fun _ hX ↦ List.mem_cons_of_mem _ hX) hm (edgeOk2_within ok_hsRet) hg
  have hB : hsBlk K (gOf [(54, .var 43)] (hsRet.envAt k g st.data) 53) ++ bl = (g 53, 4 * K) :: bl :=
    congrArg (· ++ bl) (hsBlk_pos hP.nz _)
  exact .done _ (.inl ⟨_, At2.next hA hm hpc' ok_hsRet (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (frameAl_carry (A := hsRet) (B := p451) (g := g) (d := st.data)
        (mA := []) (mB := []) rfl rfl (by rfl) (by rfl)
      fun q hq ↦ hA.m.bounds q.1 q.2 hq)
    (frame_covD (A := hsRet) (B := p451) (mA := [(52, 32), (156, 16)]) (mB := [(52, 32), (156, 16)])
      rfl rfl rfl rfl (by rfl))
    { toPAft := by
        have h := hL
        rw [← hB] at h
        exact h
      buf := fun h ↦ absurd h hP.nz
      new := fun _ ↦ hP.new h53
      cap := (hP.ghosts 43 (by decide)).trans h43 }⟩)

/-- **`hint_streams`' buffer**, from the dispatch's end (381) to 451 or an allocation failure's stop. -/
theorem post_p451 (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hmal : MallocSpec c.rt c.S)
    (h43 : g0 43 = BitVec.ofNat 64 K) (hf : 4 * K ≤ 2 ^ 63 - 4) (hM : HeldM c bl M)
    (hA : AtD k c D post (PAft c g0 bl M) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtD k c D p451 (PHs c g0 bl M K) g' st') ∨
      AllocAbort st') st :=
  (post_step hp he h43 hf hM hA).bind fun _ ⟨_, h1⟩ ↦
    (al4_step hp he hl hmal h43 hf hM h1).bind fun _ h ↦ h.elim (fun h2 ↦ .done _ (.inl h2))
      fun ⟨_, h2⟩ ↦ hsRet_step hp he h43 hM h2

#guard_axioms post_p451

end

end ProverX64V3Clmul.Execute.ExecOnce
