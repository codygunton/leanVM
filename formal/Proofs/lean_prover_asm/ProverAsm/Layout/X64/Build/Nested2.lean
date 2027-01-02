module

public import ProverAsm.Layout.X64.Build.Nested
import ProverAsm.Heavy

/-!
# The bytes that D3's site leaves (x86-64)

`joined_same`: from D3's site (`JoinedAt`, the cut `s` at 1856 and `st` at 2009), each byte of the committed stack `q` that is outside the `KECCAK` column is as at 1856. `cut_base`: the column's base is ghost 204.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover.KeccakGkr
open ProverAsm.Model.Witness.Columns
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2 ProverAsm.Layout.X64.Build.S3
open ProverAsm.Layout.X64.Build.Disp ProverAsm.Layout.X64.Build.Back ProverAsm.Layout.X64.Build.S4

set_option Elab.async false

public section

section
variable [Host] {rt₀ rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {cd : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {s st : MachineState}

/-- **What D3's site leaves of `q`**: a byte of the committed stack that the column does not cover is as at 1856. The column has `50 · steps` words, `steps = 2 ^ L`. -/
theorem joined_same (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hmem : 0 < a.mem.len)
    (hJ : JoinedAt none rt S σ0 T pool wp cell sc a cd tb m0 g s st) :
    ∃ L, stepsOf a = 2 ^ L ∧ ∀ q, InRange (g 95) (8 * (g 94).toNat) q → ¬ InRange (g 204) (8 * (50 * 2 ^ L)) q →
      st.data.dmem.get? q = s.data.dmem.get? q := by
  obtain ⟨L, σ, σ1, l1, hA, hR, hV, h3, E⟩ := hJ
  obtain ⟨hB, b, wins, w1, w2, w3, w4, σ', ba, P, hb, rfl, hpad⟩ := hV
  have hsame := split_same w1
  have hqs : b.q.size = (g 94).toNat := split_size w1
  have hw3 : 50 * 2 ^ L ≤ (wins.getD 5 Win.empty).len := by
    rw [← hR.steps, ← show qkeccakSlots = 50 from qkeccakSlots_eq]; exact w3
  have hq0 : 0 < b.q.size := by
    have h1 := (split_win w1 5).2
    rw [show (bufs0 (g 94).toNat (stepsOf a)).q.size = (g 94).toNat from Array.size_replicate ..] at h1
    have := Nat.two_pow_pos L
    omega
  have hpos := blocks_pos (ba := ba) h hmem hB.base hq0 hsame
  have hfr := fun x (hx : x ∈ blocksE g ba b) ↦ hb.fresh x hx (hpos x hx)
  have hwr : ∀ {q}, ¬ InRange (rspOf m0) 2888 q →
      ∀ w ∈ D3.wr3, ¬ InRange (rspOf m0 + BitVec.ofNat 64 w.1) w.2 q := fun {q} hq w hw hin ↦ by
    have hle : w.1 + w.2 ≤ 2888 := (by decide : ∀ w ∈ D3.wr3, w.1 + w.2 ≤ 2888) w hw
    obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    rw [add_ofNat_add] at hq
    exact hq (inR _ (by omega))
  have hsm : ∀ x ∈ blocksE g ba b, ∀ q, InRange x.1 x.2 q → ¬ InRange (g 204) (8 * (50 * 2 ^ L)) q →
      st.data.dmem.get? q = s.data.dmem.get? q := fun x hx q hq hc ↦ by
    have ho := (hb.byte hx hq).2.1
    obtain ⟨n1, n2⟩ := loose_nf h hS8 (loose_own (sc := sc) (T := T) (a := a) ho)
    exact E.same q (JobByte.fresh h P (hfr x hx).1 (fun i hi ↦ fresh_ne h (hfr x hx) (hpos x hx) hi) hq
      (looseF_own ho)) hc (fun he ↦ n2 (by rw [he]; simp [InRange])) (hwr n1)
  have hqm : (g 95, 8 * (g 94).toNat) ∈ blocksE g ba b := by
    unfold blocksE BufAddrs.blocks
    rw [← hb.q, ← hqs]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ List.mem_cons_self))))
  exact ⟨L, hR.steps, fun q hq hc ↦ hsm _ hqm q hq hc⟩

/-- The column's base is the frame's word `1680`. -/
theorem cut_base {cold : Option Nat} (hA : AtT cd m0 c1856 (S3.PD cold rt S σ0 T pool wp cell sc a cd tb m0) g s) :
    windowBase s.data = g 204 := by
  have hrsp : rspOf s.data = rspOf m0 := rsp_cut hA rfl rfl
  have r0 : (c1856.envAt cd g s.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA rfl s.data
  have := D1.word_at hA (r := 0) (o := 1688) (v := .var 204) (by decide +kernel) r0 rfl
  rw [Fragment.fragBase_add m0 (by decide), ← hrsp] at this
  unfold windowBase
  rw [show frameWord s.data 1680 = (g 204).toNat from this.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end

#guard_axioms ProverAsm.Layout.X64.Build.joined_same
#guard_axioms ProverAsm.Layout.X64.Build.cut_base

end ProverAsm.Layout.X64.Build
