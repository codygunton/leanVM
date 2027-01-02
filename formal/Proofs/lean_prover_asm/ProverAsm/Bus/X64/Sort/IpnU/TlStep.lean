module

public import ProverAsm.Bus.X64.Sort.IpnU.Rev

/-!
# `ipnsort<usize>`: a single element of the reverse

`tl_step`: the swap of two elements, then the next, or the return, the slice reversed.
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

/-- **A single element of the reverse**: its swap, then the next, or the return. -/
theorem tl_step (hp : Placed code k) (hpre : Pre elem rt S σ xs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP elem k S xs m0 tl (PTl rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => DonePS NoStop elem rt S σ xs m0 st' ∨
      ∃ g', AtP elem k S xs m0 tl (PTl rt σ xs m0) g' st' ∧ (g 29).toNat < (g' 29).toNat) st := by
  obtain ⟨hdf, hinv0, hdesc, t, ht0, ht, hv, h24, h23, h31, h29, h26, h27⟩ := hA.p
  obtain ⟨hnw, h60, hn⟩ := slice_ends hpre
  have hmap : Mapped st.data.dmem (reg m0 .rdi) (8 * xs.length) := by
    have := ElemsAt.mapped usizeAt_mapped hv; rwa [revK_length] at this
  let E := tl.envAt k g st.data
  have hvars : ∀ j, E.vars j = g j := fun _ => rfl
  have sw : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      writesWithin Sy (swapLim 8 1) = true → swapOk 8 1 Sy.mem = true →
      rt.Inv σ st'.data.dmem ∧ ElemsAt UsizeAt 8 st'.data.dmem (reg m0 .rdi) (revK xs (t + 1)) ∧
      ∀ a, InLim E (swapLim 8 1) a → InRange (reg m0 .rdi) (8 * xs.length) a :=
    fun hm hw hok => by
      have hso := hm.sameOutside_within hA.wf hw
      obtain ⟨hv', hlim⟩ := swap_leaf (by decide) usizeAt_moves hm.mem hso hok (k := t) (by omega) hnw
        (by show some (g 26, 8) = _; rw [h26]) (by show some (g 27, 8) = _; rw [h27]) hmap hv
      exact ⟨swap_inv hpre hinv0 hso hlim, hv', hlim⟩
  have hT : ∀ b : Bool, eqT.eval E = b → (b ↔ xs.length / 2 = t + 1) := fun b h => by
    rw [eqT, ev_eq, ev_var, ev_sub, ev_var, ev_lit, hvars, hvars, h31, h24] at h
    have key : -BitVec.ofNat 64 (xs.length / 2) = -BitVec.ofNat 64 t - BitVec.ofNat 64 1 ↔ xs.length / 2 = t + 1 := by
      rw [show -BitVec.ofNat 64 t - BitVec.ofNat 64 1 = -BitVec.ofNat 64 1 + -BitVec.ofNat 64 t by ring]
      exact neg_eq_neg_sub (by omega) (by omega)
    rw [← h, decide_eq_true_iff, key]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wTl ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the next element
    have hc1 : eqT.eval E = false := by have : eqT.not.eval E = true := hc.1; simpa using this
    have hne := (hT false hc1).not.mp (by simp)
    obtain ⟨hinv, hv', hlim⟩ := sw hm wwTl0 swTl0
    have e29 : gOf σ5 E 29 = reg m0 .rdi + BitVec.ofNat 64 (8 * (t + 1)) := by
      show (Sym.bin .add .W64 (.lit 8) (.var 29)).eval E = _
      rw [ev_add, ev_lit, ev_var, hvars, h29]
      bv_ring
    refine .done _ (.inr ⟨_, to_tl hpre hA rfl hm hpc okTlTl hlim rfl
      ⟨(Coarsen.df_leaf hm).trans hdf, hinv, hdesc, t + 1, by omega, by omega, hv', ?_, h23, h31, e29, ?_, ?_⟩, ?_⟩)
    · show (Sym.bin .sub .W64 (.var 24) (.lit 1)).eval E = _
      rw [ev_sub, ev_lit, ev_var, hvars, h24]
      bv_ring
    · show (Sym.bin .add .W64 (.lit 8) (.var 26)).eval E = _
      rw [ev_add, ev_lit, ev_var, hvars, h26]
      bv_ring
    · show (Sym.bin .add .W64 (.lit 18446744073709551608) (.var 27)).eval E = _
      rw [ev_add, ev_lit, ev_var, hvars, h27]
      bv_ring
    · show (g 29).toNat < (gOf σ5 E 29).toNat
      rw [e29, h29, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
  · -- the return
    have he := (hT true (by have : eqT.not.eval E = false := hc.1; simpa using this)).mp rfl
    obtain ⟨hinv, hv', hlim⟩ := sw hm wwTl1 swTl1
    rw [← he, revK_half] at hv'
    exact .done _ (.inl (rev_done hpre hA rfl rfl hm hpc okTlRet hlim ((Coarsen.df_leaf hm).trans hdf) hinv hdesc
      hv'))

end

end

end ProverAsm.Bus.X64.Sort.IpnU
