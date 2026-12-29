module

public import ProverAsm.Commit.X64.Absorb.A8
public import ProverAsm.Commit.X64.Absorb.CLd
import ProverAsm.Heavy

/-!
# `MerkleBuilder::absorb`: from `c8` to the load of the `Once` word

`c8_callR` goes through the load and decides by the word at the entry. `c8_loadG` stops at the load, with the same
checks done: the block aligned, a power of two and inside the tree. Up to there `absorb` reads nothing of the header's
`OnceLock` (`LiftO`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf)

open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- At `cLd`: the runtime, the shape and the block; the builder's buffers as at the entry. It says nothing of the
`OnceLock`. -/
def PLd [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (X : BitVec 64 → Prop) (st : Builder)
    (first : Nat) (xs : List K) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ RtIn rt σ0 m0 X σ0 d ∧ Shape st xs g ∧ Block st first g ∧ ∀ a, X a → d.dmem.get? a = m0.dmem.get? a

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **From `c8` to the load of the `Once` word** (`c8_loadG`), from what `absorb` asks up to there (`AbsorbPreL`). -/
theorem c8_loadG {tr : MachineState → (MachineState → Prop) → Prop} (hlift : LiftO S m0 tr) (hp : Placed code k)
    (h : AbsorbPreL rt S σ0 st np up ups fp first xs m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c8 (P8 rt σ0 m0 (Xa m0 st np up ups fp) st xs) g s0
      (rtRel σ0.own)) :
    Eventually tr (fun s => (AtStop s ∧ ¬ Whole st first xs fp) ∨
      ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cLd (PLd rt σ0 m0 (Xa m0 st np up ups fp) st first xs) g' s
        (rtRel σ0.own)) s0 := by
  have hrt := h.run
  have hX : ∀ a, Xa m0 st np up ups fp a → ¬scratchRet m0 S a := fun a => lead_xa h
  obtain ⟨⟨hdf, hσ, h22, h21, h20, hxk⟩, h23, hmul, hcut⟩ := hA.p
  have hshape : Shape st xs g := ⟨h22, h21, h20, h23, hmul, hcut⟩
  have hL := h.lenB
  have hb0 : 0 < st.leaves.rowBytes := h.leaf.1
  have hn63 : (g 20).toNat < 2 ^ 63 := by rw [h20]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hL
  obtain ⟨K, hNK, hK62⟩ := h.pow
  have hNU := h.leavesU
  have hN62 : st.numLeaves ≤ 2 ^ 62 := by rw [hNK]; exact Nat.pow_le_pow_right (by decide) hK62
  have hfN := h.firstN
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hf4 : (g 4).toNat = first := by rw [h4]; exact h.rsi
  -- the regions, the load of the leaves' count
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hregOk : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c8.envAt k g s0.data).regions[r]? = some (b, n) →
      RegOk σ0 S m0 (Xa m0 st np up ups fp) fsz b n := fun r b n hr => by
    rw [hreg] at hr
    exact lead_regs h (List.mem_of_getElem? hr)
  have hb1 : (c8.envAt k g s0.data).regions[1]? = some (reg m0 .rdi, 328) := by rw [hreg]; rfl
  have l312 : (c8.envAt k g s0.data).load 1 312 8 = BitVec.ofNat 64 st.numLeaves :=
    load_mine hrt hS hA (by decide) hb1 hNU (lead_mine8 h (by decide))
  -- a block that passes the checks
  have hpopW : Whole st first xs fp →
      CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (g 20)) (BitVec.ofNat 64 1) = true := fun hw => by
    obtain ⟨b, hb, -⟩ := hw.count hb0 h20
    have hb64 : b < 64 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by rw [← hb]; exact (g 20).isLt)
    rw [show g 20 = BitVec.ofNat 64 (2 ^ b) by rw [← hb, BitVec.ofNat_toNat, BitVec.setWidth_eq]]
    exact popcnt_two_pow b hb64
  have halW : Whole st first xs fp → CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 20)
      (BitVec.ofNat 64 18446744073709551615)) (g 4)) (BitVec.ofNat 64 0) = true := fun hw => by
    obtain ⟨b, hb, -, hd, -⟩ := hw.count hb0 h20
    exact aligned_zero hb (by rw [hf4]; exact hd)
  have hleW : Whole st first xs fp →
      ¬ (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 4) (g 20)) ((c8.envAt k g s0.data).load 1 312 8) &&
        !CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 4) (g 20)) ((c8.envAt k g s0.data).load 1 312 8)) = true :=
      fun hw hc => by
    obtain ⟨b, hb, -, -, hd, -⟩ := hw.count hb0 h20
    have h1 := above hc
    have h2 : (BinOp.apply .add .W64 (g 4) (g 20)).toNat = first + 2 ^ b := by
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add]
      rw [hf4, hb]
      exact Nat.mod_eq_of_lt (by omega)
    rw [l312, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h2] at h1
    omega
  -- the block, from the walk's conditions
  have hblock : ∀ {g' : Nat → BitVec 64},
      (SBool.not (.cmp .eq .W32 (.un .popcnt .W64 (.var 20)) (.lit 1))).eval (c8.envAt k g s0.data) = false →
      (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.bin .add .W64 (.var 20) (.lit 18446744073709551615))
        (.var 4)) (.lit 0))).eval (c8.envAt k g s0.data) = false →
      (SBool.and (.not (.cmp .ult .W64 (.bin .add .W64 (.var 4) (.var 20)) (.load 1 312 8)))
        (.not (.cmp .eq .W64 (.bin .add .W64 (.var 4) (.var 20)) (.load 1 312 8)))).eval
          (c8.envAt k g s0.data) = false →
      (∀ j, g' j = (sv σO j).eval (c8.envAt k g s0.data)) → Block st first g' := by
    intro g' hc1 hc2 hc3 hg'
    simp only [SBool.eval, Sym.eval, Bool.not_eq_false'] at hc1 hc2 hc3
    rw [l312] at hc3
    refine block_of (n := g 20) (f := g 4) hf4 hfN hN62 hn63 hc1 hc2 hc3 (by rw [hg' 20]; rfl)
      (by rw [hg' 25]; rfl) ?_
    rw [hg' 24]
    show BinOp.apply .shr .W64 ((c8.envAt k g s0.data).load 1 312 8) (UnOp.apply .ctz .W64 (g 20)) = _
    rw [l312]
  -- the walk stores to the frame alone, and does not read the `OnceLock`
  have hfit := headGap_fits (k := k) (A := c8) (d := s0.data) hreg rfl
  have hin := headGap_in (k := k) (A := c8) (d := s0.data) hrt hS hreg
  refine At2.walkGap hlift hp hA hfit hin (cuts := cutsLd) (jt := jumpTable code) (wLdGap.trans wLd)
    ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun s ⟨hm, hc, hpc⟩ =>
      (panic_walkGap hlift hp hA.wf wLd_noRet.1 hfit (wLdP274aGap.trans wLdP274a) hpc hm hin).monoR
        fun _ h => .inl ⟨⟨_, by simp [stopEntries], h⟩, fun hw => by
          have h1 : (!CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (g 20)) (BitVec.ofNat 64 1)) = true := hc.1
          rw [hpopW hw] at h1
          cases h1⟩,
    fun s ⟨hm, hc, hpc⟩ =>
      (panic_walkGap hlift hp hA.wf wLd_noRet.2.1 hfit (wLdP274bGap.trans wLdP274b) hpc hm hin).monoR
        fun _ h => .inl ⟨⟨_, by simp [stopEntries], h⟩, fun hw => by
          have h1 : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 20)
            (BitVec.ofNat 64 18446744073709551615)) (g 4)) (BitVec.ofNat 64 0)) = true := hc.1
          rw [halW hw] at h1
          cases h1⟩,
    fun s ⟨hm, hc, hpc⟩ =>
      (panic_walkGap hlift hp hA.wf wLd_noRet.2.2 hfit (wLdP286Gap.trans wLdP286) hpc hm hin).monoR
        fun _ h => .inl ⟨⟨_, by simp [stopEntries], h⟩, fun hw => hleW hw hc.1⟩,
    fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact .done _ (.inr ⟨_, hA.nextF (B := cLd) hm hpc (k0 := 18) (σ := σO) (p := 3) (lim := limF)
    eLd_ok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) eLd_cov h)) .inr)
    ⟨(df_leaf hm).trans hdf,
      rtIn_leaf hrt hS hX hA hregOk hm eLd_ww (by decide) (got_not_frame hrt hS hA rfl (by decide)) hσ,
      hshape.of_eq fun j h1 h2 => gO_low h1 h2, hblock hc.2.2.1 hc.2.1 hc.1 fun _ => rfl,
      lead_leaf h hS hA rfl hm eLd_ww hxk⟩⟩)

end

end

#guard_axioms c8_loadG

end ProverAsm.Commit.X64.Absorb
