module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.MergeHd
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `drift::sort`'s calls of `quicksort` on a window

`qs_at`: a call leaf of `quicksort` at the frame's base on the window `M` of the slice, which holds
`P ++ M ++ R`, with the whole scratch and no ancestor, to the cut after the call: by `quicksort`'s
contract the slice holds `P ++ M' ++ R`, `M'` a permutation of `M`, the frame's bytes as at the call.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure03
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv RegsOk BornApart CallFoot)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-- **A call of `quicksort` on a window of the slice**, from a cut with no born region. -/
theorem qs_at (hb : Base rt S σ xs [] m0) (hS : F ≤ S) (h14 : xs.length ≤ 2 ^ 14) {Sq L : Nat}
    (hqs : QsSpec rt Sq L) (hSq : Sq + F ≤ S) {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st) (hcA : FrameCut A) (hcB : FrameCut B)
    (hdB : (0, 0, F) ∈ B.dirty) (hbd : B.bounds = []) (hbnA : A.born = []) (hal0 : B.aliases = [])
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp0 : Sy.reg .rsp = some (.ptr 0 0))
    {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call qsLabel i)) (hi : B.i = i)
    {σ' : List (Nat × Sym)} {p : Nat} (hok : callOk2 σ' [] [] A B p Sy (writable A) [] [] = true)
    {P M R : List Ent} (hv : ElemsAt EntAt 32 st1.data.dmem (reg m0 .rdi) (P ++ M ++ R))
    (hlen : (P ++ M ++ R).length = xs.length)
    (hrdi : reg st1.data .rdi = reg m0 .rdi + BitVec.ofNat 64 (32 * P.length))
    (hrsi : reg st1.data .rsi = BitVec.ofNat 64 M.length) (hrdx : reg st1.data .rdx = reg m0 .rdx)
    (hrcx : reg st1.data .rcx = reg m0 .rcx) (hr8 : (reg st1.data .r8).toNat % 2 ^ 32 ≤ L)
    (hr9 : reg st1.data .r9 = 0) (hMk : M.length ≤ (reg m0 .rcx).toNat)
    (hreg : RegsOk F σ S m0 B (gOf σ' (A.envAt k g st.data)))
    (hba : BornApart B (gOf σ' (A.envAt k g st.data)))
    (hQ' : ∀ d2 : MachineData, ∀ M' : List Ent, M'.Perm M →
      ElemsAt EntAt 32 d2.dmem (reg m0 .rdi) (P ++ M' ++ R) →
      (∀ a, Kit.FrameByte F m0 a → d2.dmem.get? a = st1.data.dmem.get? a) →
      Q' (gOf σ' (A.envAt k g st.data)) d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') g' st2) st1 := by
  obtain ⟨hdf, hinv, -, -, -, -⟩ := hA.p
  have hww := (Kit.ww_of_callOk2 hok).1
  have hrsp := Kit.rsp_at hA hcA hm hrsp0
  have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hbv : Kit.BornVS m0 A g := fun r hr => by rw [hbnA] at hr; cases hr
  have hkeep1 := Kit.keeps_leaf hb hS hA hcA hbv hm hww
  have hinv1 := Kit.inv_leaf hb hS hA hcA hbv hm hww hinv
  have hnw := hb.v_end
  have hlen' := hlen
  simp only [List.length_append] at hlen'
  have hw : Kit.Within (reg m0 .rdi + BitVec.ofNat 64 (32 * P.length), 32 * M.length)
      (reg m0 .rdi, 32 * xs.length) := by
    unfold Kit.Within
    simp only
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hwin : Kit.InVS m0 xs (reg m0 .rdi + BitVec.ofNat 64 (32 * P.length), 32 * M.length) := .inl hw
  have hscr : Kit.InVS m0 xs (reg m0 .rdx, 32 * (reg m0 .rcx).toNat) := .inr ⟨le_rfl, le_rfl⟩
  have hap : Apart (reg m0 .rdi + BitVec.ofNat 64 (32 * P.length)) (32 * M.length)
      (reg m0 .rdx) (32 * (reg m0 .rcx).toNat) :=
    Kit.Within.apart hw ⟨le_rfl, le_rfl⟩ (List.rel_of_pairwise_cons hb.regions.2 (List.mem_cons_self ..))
  have hPc : QsPre rt Sq σ L M st1.data := by
    have hMv := (Kit.elems_split (Kit.elems_split hv).1).2
    rw [off] at hMv
    refine ⟨Kit.callee_rtPre hb hSq hrsp hk01 hkeep1 hinv1, (by call_rule (ProverAsm.Bus.X64.Coarsen.df_leaf hm).trans hdf),
      by rw [hrdi]; exact hMv, by rw [hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
      by omega, by rw [hrdx, hrcx]; exact fun i hi => hk01 _ (hb.2.2.2.1 i hi),
      by rw [hrcx]; exact hMk, hr8, .inl ⟨hr9, ?_⟩, by rw [hrdi, toNat_add_ofNat _ _ (by omega)]; omega⟩
    rw [hrdi, hrdx, hrcx]
    exact Kit.callee_regions hb hrsp hSq
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact (Kit.InVS.ok hb hwin).1
        · exact (Kit.InVS.ok hb hscr).1)
      (List.pairwise_pair.mpr hap)
  refine Eventually.mono (Kit.call_at (Stp := fun _ => False) hb hS hSq hA hcA hcB hdB hbd hm hrsp hpc
    (Pc := QsPre rt Sq σ L M) (Qc := SortBcPost rt Sq σ M)
    (fun m1 h => (hqs σ M m1 h).mono fun _ h => .inl h) hPc hi hok
    (G := SlScr st1.data M.length)
    (fun a h => h.elim (fun h => Kit.InVS.vs hb hwin (by rwa [hrdi] at h))
      fun h => .inr (by rwa [hrdx, hrcx] at h))
    (fun r b n hr hbn => by rw [hbnA] at hbn; cases hbn) (fun a ⟨q, hq, _⟩ => by cases hq)
    (fun _ ⟨_, hpost, _, _, hdf2, hh2⟩ => ⟨hpost, hdf2, hh2⟩) hreg hba
    (fun _ _ q hq => by rw [hal0] at hq; cases hq) ?_) fun _ h => h.elim id False.elim
  intro d2 ⟨ys, hpost, hys, hperm', hdf2, hh2⟩ hkeep2 hso
  have hso' : SameOutside st1.data.dmem d2.dmem
      (CallFoot σ Sq m0 st1.data (reg m0 .rdi + BitVec.ofNat 64 (32 * P.length)) (32 * M.length)) :=
    hso.mono fun a h => by
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · rcases h with h | h
        · exact .inr (.inr (.inl (.inl (by rwa [hrdi] at h))))
        · exact .inr (.inr (.inl (.inr (by rwa [hrdx, hrcx] at h))))
      · exact .inr (.inr (.inr h))
  exact hQ' d2 ys hperm'
    (Kit.window_after hb hSq hrsp hlen hv hso' (by rw [← hrdi]; exact hys) hperm'.length_eq)
    fun a ha => Kit.frame_after hb hS hSq hrsp hk01 (fun a h => Kit.InVS.vs hb hwin h) hso' ha

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
