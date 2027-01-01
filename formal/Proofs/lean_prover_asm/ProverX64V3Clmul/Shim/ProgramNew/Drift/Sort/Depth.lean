module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Reverse
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.WalksM

/-!
# `drift::sort`: the next run's depth

`dp_step`: from `dp`, the next run's depth in the merge tree (ghost 49), at most `64` whatever the
scaled midpoints (`depth_le`); then the push (`ps`) when the stack has fewer than two entries, else
the merge loop's head (`mh`). The walk keeps the slice and the run stack.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure03
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv RegsOk BornApart)

set_option Elab.async false

@[expose] public section

theorem frameCut_ps : FrameCut ps := ⟨rfl, fun q hq => by simpa [ps, mcut] using hq⟩
theorem frameCut_mh : FrameCut mh := ⟨rfl, fun q hq => by simpa [mh, mcut] using hq⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-- **From `dp`**: the depth, then the push or the merge loop's head. -/
theorem dp_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 xs eager)) g' st' ∧ g' 23 = g 23) ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 xs eager)) g' st' ∧
        g' 23 = g 23)) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, -, hmg, W, N, R, rs, ds, ⟨hv, hperm, hruns, hbot, hst, hds⟩, hN, hNR, h23, h26, hN0⟩ :=
    hA.p
  have hNe : N ≠ [] := List.ne_nil_of_length_pos hN0
  have hlen : (W ++ (N ++ R)).length = xs.length := hperm.length_eq
  have e17 := Kit.base17 hA
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := dp) (r := 1) (j := 18) (n := 8) rfl] at this
  have hr0 : (dp.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by
    rw [← e17]; rfl
  have h49 : (gOf σDp (dp.envAt k g st.data) 49).toNat ≤ 64 := ProverAsm.Model.Sort.Drift.depth_le _
  have hleaf : ∀ {Sy : SState} {s : MachineState} {B : Cut2} {Q : List Ent → List Nat → Prop},
      Match (dp.envAt k g st.data) Sy s.data → edgeOkF 18 σDp dp B 2 Sy (writable dp) = true →
      StackKept Sy = true → Q N ds →
      Next m0 xs eager (gOf σDp (dp.envAt k g st.data)) s.data.dmem Q := by
    intro Sy s B Q hm hok hs hQ
    obtain ⟨hww, -⟩ := Kit.ww_of_edgeOkF hok
    exact ⟨W, N, R, rs, ds, ⟨Kit.v_leaf hb hS hA frameCut_dp rfl hm hww hlen hv, hperm, hruns,
      hbot, stackAt_leaf hm hr0 hs hst hds, hds⟩, hN, hNR, h23, h26, hQ⟩
  have hrl := hds.length_le
  rw [hst.1] at hrl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wDp ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- fewer than two entries: the push
    have c := ult_true (E := dp.envAt k g st.data) (a := .var 26) (b := .lit 2) hc.1
    change (g 26).toNat < 2 at c
    refine .done _ (.inl ⟨_, leaf0b hb hS hA frameCut_dp frameCut_ps rfl rfl rfl rfl (by decide) hm hpc okDpPs
      e17 e18 (fun q hq => ?_) ⟨hmg, h49, hleaf hm okDpPs wDp_stack.1 (Q := fun N ds =>
        (N = [] → (gOf σDp (dp.envAt k g st.data) 49).toNat = 0) ∧
          (ds.length < 2 ∨ ds.getLastD 0 < (gOf σDp (dp.envAt k g st.data) 49).toNat))
        ⟨fun h => absurd h hNe, .inl (by rw [hst.1]; omega)⟩⟩, rfl⟩)
    simp only [ps, mcut, List.mem_singleton] at hq
    subst hq
    show (g 26).toNat < 66
    omega
  · -- two entries or more: the merge loop
    have c := ult_false (E := dp.envAt k g st.data) (a := .var 26) (b := .lit 2) hc.1
    change 2 ≤ (g 26).toNat at c
    refine .done _ (.inr ⟨_, leaf0b hb hS hA frameCut_dp frameCut_mh rfl rfl rfl rfl (by decide) hm hpc okDpMh
      e17 e18 (fun q hq => ?_) ⟨hmg, h49, hleaf hm okDpMh wDp_stack.2
        (Q := fun N ds => (N = [] → (gOf σDp (dp.envAt k g st.data) 49).toNat = 0) ∧ 2 ≤ ds.length)
        ⟨fun h => absurd h hNe, by rw [hst.1]; omega⟩⟩, rfl⟩)
    simp only [mh, mcut, List.mem_singleton] at hq
    subst hq
    show (g 26).toNat < 67
    omega

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
