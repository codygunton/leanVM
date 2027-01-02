module

public import ProverAsm.Bus.X64.Sort.IpnU.Rev

/-!
# `ipnsort<usize>`: a block of the reverse

`rv_step`: the swap of `8` elements with `8` (`swap_leaf`), then the next block, the return, or the single elements.
-/

namespace ProverAsm.Bus.X64.Sort.IpnU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Std.UsizeLt

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}

/-- Where a block of the reverse goes: the return, the next block, or the single elements. -/
def RvNext (k S : Nat) (rt : Runtime) (σ : RtState) (xs : List Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (st' : MachineState) : Prop :=
  DonePS NoStop elem rt S σ xs m0 st' ∨
    (∃ g', AtP elem k S xs m0 rv (PRv rt σ xs m0) g' st' ∧ (g 29).toNat < (g' 29).toNat) ∨
    ∃ g', AtP elem k S xs m0 tl (PTl rt σ xs m0) g' st'

/-- **A block of the reverse**: the swap of `8` elements with `8`, then the next block, the return, or the single
elements. -/
theorem rv_step (hp : Placed code k) (hpre : Pre elem rt S σ xs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP elem k S xs m0 rv (PRv rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (RvNext k S rt σ xs m0 g) st := by
  obtain ⟨hdf, hinv0, hdesc, j, hj, hv, h24, h23, h25, h28, h30, h29, h26, h27⟩ := hA.p
  obtain ⟨hnw, h60, hn⟩ := slice_ends hpre
  have hmap : Mapped st.data.dmem (reg m0 .rdi) (8 * xs.length) := by
    have := ElemsAt.mapped usizeAt_mapped hv; rwa [revK_length] at this
  let E := rv.envAt k g st.data
  have hvars : ∀ j, E.vars j = g j := fun _ => rfl
  have sw : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      writesWithin Sy (swapLim 8 8) = true → swapOk 8 8 Sy.mem = true →
      rt.Inv σ st'.data.dmem ∧ ElemsAt UsizeAt 8 st'.data.dmem (reg m0 .rdi) (revK xs (8 * j + 8)) ∧
      ∀ a, InLim E (swapLim 8 8) a → InRange (reg m0 .rdi) (8 * xs.length) a :=
    fun hm hw hok => by
      have hso := hm.sameOutside_within hA.wf hw
      obtain ⟨hv', hlim⟩ := swap_leaf (by decide) usizeAt_moves hm.mem hso hok (k := 8 * j) (by omega) hnw
        (by show some (g 26, 64) = _; rw [h26]) (by show some (g 27, 64) = _; rw [h27]) hmap hv
      exact ⟨swap_inv hpre hinv0 hso hlim, hv', hlim⟩
  have hB : ∀ b : Bool, eqB.eval E = b → (b ↔ xs.length / 16 = j + 1) := fun b h => by
    rw [eqB, ev_eq, ev_var, ev_add, ev_lit, ev_var, hvars, hvars, h30, h24, m8] at h
    subst h
    rw [decide_eq_true_iff, show (-8 : BitVec 64) = -BitVec.ofNat 64 8 from rfl,
      neg_eq_neg_sub (x := 8 * (xs.length / 16)) (y := 8 * j) (c := 8) (by omega) (by omega)]
    omega
  have hH : ∀ b : Bool, eqH.eval E = b → (b ↔ xs.length / 2 = 8 * (xs.length / 16)) := fun b h => by
    rw [eqH, ev_eq, ev_var, ev_var, hvars, hvars, h25, h28] at h
    subst h
    rw [decide_eq_true_iff, ofNat_inj (by omega) (by omega)]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wRv ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the next block
    have hc1 : eqB.eval E = false := by have : eqB.not.eval E = true := hc.1; simpa using this
    have hne := (hB false hc1).not.mp (by simp)
    obtain ⟨hinv, hv', hlim⟩ := sw hm wwRv0 swRv0
    have e29 : gOf σ3 E 29 = reg m0 .rdi + BitVec.ofNat 64 (8 * (8 * (j + 1)) + 32) := by
      show (Sym.bin .add .W64 (.lit 64) (.var 29)).eval E = _
      rw [ev_add, ev_lit, ev_var, hvars, h29]
      bv_ring
    refine .done _ (.inr (.inl ⟨_, to_rv hpre hA rfl hm hpc okRvRv hlim rfl
      ⟨(Coarsen.df_leaf hm).trans hdf, hinv, hdesc, j + 1, by omega,
        by rw [show 8 * (j + 1) = 8 * j + 8 by omega]; exact hv', ?_, h23, h25, h28, h30, e29, ?_, ?_⟩, ?_⟩))
    · show (Sym.bin .add .W64 (.lit 18446744073709551608) (.var 24)).eval E = _
      rw [ev_add, ev_lit, ev_var, hvars, h24]
      bv_ring
    · show (Sym.bin .add .W64 (.lit 64) (.var 26)).eval E = _
      rw [ev_add, ev_lit, ev_var, hvars, h26]
      bv_ring
    · show (Sym.bin .add .W64 (.lit 18446744073709551552) (.var 27)).eval E = _
      rw [ev_add, ev_lit, ev_var, hvars, h27]
      bv_ring
    · show (g 29).toNat < (gOf σ3 E 29).toNat
      rw [e29, h29, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
  · -- the return, `n / 2 = 8 ⌊n / 16⌋`
    have hb := (hB true (by have : eqB.not.eval E = false := hc.2.1; simpa using this)).mp rfl
    have hh := (hH true hc.1).mp rfl
    obtain ⟨hinv, hv', hlim⟩ := sw hm wwRv1 swRv1
    rw [show 8 * j + 8 = xs.length / 2 by omega, revK_half] at hv'
    exact .done _ (.inl (rev_done hpre hA rfl rfl hm hpc okRvRet hlim ((Coarsen.df_leaf hm).trans hdf) hinv hdesc
      hv'))
  · -- the single elements
    have hb := (hB true (by have : eqB.not.eval E = false := hc.2.1; simpa using this)).mp rfl
    have hh := (hH false hc.1).not.mp (by simp)
    obtain ⟨hinv, hv', hlim⟩ := sw hm wwRv2 swRv2
    have hq : (q16.eval E).toNat = xs.length / 16 := by
      have e4 : g 4 = BitVec.ofNat 64 xs.length := (hA.fixed.regs .rsi).trans (rsi_eq hpre)
      show ((Sym.bin .shr .W64 (.var 4) (.lit 4)).eval E).toNat = _
      rw [ev_shr _ _ rfl, ev_var, hvars, e4, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow]
      omega
    have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    have e4 : g 4 = BitVec.ofNat 64 xs.length := (hA.fixed.regs .rsi).trans (rsi_eq hpre)
    have h1 : tl1.eval E = reg m0 .rdi + BitVec.ofNat 64 (8 * (8 * (xs.length / 16))) := by
      show (Sym.bin .add .W64 (.var 5) (.bin .shl .W64 q16 (.lit 6))).eval E = _
      rw [ev_add, ev_shl _ _ rfl, ev_var, hvars, e5]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, hq, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    have hI : tlI.eval E = -BitVec.ofNat 64 (8 * (xs.length / 16)) := by
      show (Sym.un .neg .W64 (.bin .mul .W64 q16 (.lit 8))).eval E = _
      rw [ev_neg, ev_mul, ev_lit]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, hq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hE : tlE.eval E = reg m0 .rdi + BitVec.ofNat 64 (8 * xs.length - 8) := by
      show (Sym.bin .add .W64 (.lit 18446744073709551608) endS).eval E = _
      rw [ev_add, ev_lit, ev_endS (by rw [hvars, e5]) (by rw [hvars, e4])]
      bv_ring
    refine .done _ (.inr (.inr ⟨_, to_tl hpre hA rfl hm hpc okRvTl hlim rfl
      ⟨(Coarsen.df_leaf hm).trans hdf, hinv, hdesc, 8 * (xs.length / 16), le_refl _, by omega,
        by rw [hb, show 8 * (j + 1) = 8 * j + 8 by omega]; exact hv', hI, hE, ?_, h1, h1, ?_⟩⟩))
    · show (Sym.un .neg .W64 (.var 25)).eval E = _
      rw [ev_neg, ev_var, hvars, h25]
    · show (Sym.bin .add .W64 tlE (.bin .mul .W64 tlI (.lit 8))).eval E = _
      rw [ev_add, ev_mul, ev_lit, hE, hI]
      bv_ring

end

end

end ProverAsm.Bus.X64.Sort.IpnU
