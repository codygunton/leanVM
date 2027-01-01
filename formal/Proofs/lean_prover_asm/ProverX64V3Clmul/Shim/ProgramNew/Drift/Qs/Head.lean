module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.PartFacts
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.WalksP
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Med3H
public import ProverAsm.Model.Sort.Drift
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `quicksort`: the loop's head and the pivot

- `ep_step`: above `32` entries, from the entry to the loop's head `lp`, `cur` the whole slice.
- `lp_step`: the limit `0` (`dr`), the median of three entries (`md`) or `median3_rec`'s (`m3`).
- `dr_step`: eager `drift::sort` on `cur`, to the return `x`.
- `md_step`, `m3_step`: the pivot `pk`, an entry of `cur`.
- `pk_step`, `an_step`: the first partition (`p0`), or, the ancestor pivot not below the pivot, the
  equal one (`e0`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open ProverX64V3Clmul.Isa.FieldKClosure04
open Kit (Base Hv RegsOk BornApart InVS)

set_option Elab.async false

@[expose] public section

/-! ## The cuts -/

theorem c_lp : WCut lp [] [] := wcut_q _ _ _ _ _ _
theorem c_dr : WCut dr [] [] := wcut_q _ _ _ _ _ _
theorem c_dc : WCut dc [] [] := wcut_q _ _ _ _ _ _
theorem c_x : WCut x [] [] := wcut_q _ _ _ _ _ _
theorem c_ss : WCut ss [] [] := wcut_q _ _ _ _ _ _
theorem c_md : WCut md [(20, 32), (25, 32), (26, 32)] [(.var 20, 2, 0), (.var 25, 3, 0), (.var 26, 4, 0)] :=
  wcut_q _ _ _ _ _ _
theorem c_m3 : WCut m3 [] [] := wcut_q _ _ _ _ _ _
theorem c_pk : WCut pk [(27, 32)] [(.var 27, 2, 0)] := wcut_q _ _ _ _ _ _
theorem c_p0 : WCut p0 [] [] := wcut_q _ _ _ _ _ _
theorem c_e0 : WCut e0 [] [] := wcut_q _ _ _ _ _ _

theorem f_en : Kit.FrameCut F entry :=
  ⟨rfl, fun q hq => by simp [entry, Cut2.entryGot, Cut2.entry] at hq⟩

theorem f_an : Kit.FrameCut F an := ⟨rfl, fun _ hq => List.mem_singleton.mp hq⟩

/-! ## The facts -/

/-- At the loop's head, and at the limit `0`. -/
def PLp (m0 : MachineData) (xs : List Ent) (rm : List (BitVec 64 × Nat)) (L : Nat) (A cur B : List Ent)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LoopC m0 xs rm L A cur B g ∧ Sl m0 d.dmem A cur B

/-- At the median: the three entries `0`, `4 (n / 8)`, `7 (n / 8)`. -/
def PMd (m0 : MachineData) (xs : List Ent) (rm : List (BitVec 64 × Nat)) (L : Nat) (A cur B : List Ent)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LoopC m0 xs rm L A cur B g ∧ Sl m0 d.dmem A cur B ∧ (g 22).toNat ≠ 0 ∧
    g 25 = Vo m0 (32 * (A.length + 4 * (cur.length / 8))) ∧ g 26 = Vo m0 (32 * (A.length + 7 * (cur.length / 8)))

/-- After `median3_rec`: RAX an entry of `cur`. -/
def PM3 (m0 : MachineData) (xs : List Ent) (rm : List (BitVec 64 × Nat)) (L : Nat) (A cur B : List Ent)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LoopC m0 xs rm L A cur B g ∧ Sl m0 d.dmem A cur B ∧ (g 22).toNat ≠ 0 ∧
    ∃ pp < cur.length, reg d .rax = Vo m0 (32 * (A.length + pp))

/-- The pivot chosen, an entry of `cur`. -/
def PPk (m0 : MachineData) (xs : List Ent) (rm : List (BitVec 64 × Nat)) (L : Nat) (A cur B : List Ent)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LoopC m0 xs rm L A cur B g ∧ Sl m0 d.dmem A cur B ∧ (g 22).toNat ≠ 0 ∧
    ∃ pp < cur.length, g 27 = Vo m0 (32 * (A.length + pp))

/-- A partition's start: the limit less one, the pivot. -/
def PP0 (m0 : MachineData) (xs : List Ent) (rm : List (BitVec 64 × Nat)) (L : Nat) (A cur B : List Ent)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LoopC m0 xs rm L A cur B g ∧ Sl m0 d.dmem A cur B ∧ ∃ pp, Piv m0 A cur pp g

/-- At the comparison with the ancestor pivot. -/
def PAn (m0 : MachineData) (xs : List Ent) (rm : List (BitVec 64 × Nat)) (L : Nat) (A cur B : List Ent)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PP0 m0 xs rm L A cur B g d ∧ (g 23, 32) ∈ rm

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {xs A cur B : List Ent}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData} {k : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- The slice across a leaf that writes only the frame. -/
theorem sl_leaf (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {C : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {s : MachineState} {Sy : SState} (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C P g st)
    (hcA : Kit.FrameCut F C) (hm : Match (C.envAt k g st.data) Sy s.data) (hw : writesWithin Sy limF = true)
    (hl : A.length + cur.length + B.length = xs.length) (h : Sl m0 st.data.dmem A cur B) :
    Sl m0 s.data.dmem A cur B :=
  h.keep hl fun _ ho => vs_frame hb hS hA hcA hm hw (v_vs hb ho)

/-- **From the entry to the loop**, above `32` entries. -/
theorem ep_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0)
    (hv : ElemsAt EntAt 32 m0.dmem (reg m0 .rdi) xs) (hn : (reg m0 .rsi).toNat = xs.length) (h33 : 33 ≤ xs.length)
    (hL : (reg m0 .r8).toNat % 2 ^ 32 ≤ L) (hanc : reg m0 .r9 = 0 ∨ reg m0 .r9 ≠ 0 ∧ (reg m0 .r9, 32) ∈ rm) :
    Eventually (step1 Host.exe) (AtQ rt σ S m0 k lp (PLp m0 xs rm L [] xs [])) ⟨m0, Host.addrOf k⟩ := by
  have hA := Kit.entry_at (k := k) (F := F) hb hS
  have hst := hb.v_end
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wEP ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ ?_, fun s ⟨_, hc, _⟩ => ?_, trivial⟩
  · have e5 : Kit.g0 F m0 5 = Vo m0 0 := (hA.fixed.regs .rdi).trans (at_zero _).symm
    have e8 : (UnOp.apply .trunc .W32 (Kit.g0 F m0 8)).toNat = (reg m0 .r8).toNat % 2 ^ 32 := by
      rw [lim_trunc, show Kit.g0 F m0 8 = reg m0 .r8 from hA.fixed.regs .r8]
    refine ⟨_, leafN hb hS f_en hA.p.2.2.2.2.2 c_lp hA hm hpc okELp rfl
      ⟨⟨by simp, e5, ?_, ?_, h33, ?_, ?_, ?_⟩, sl_leaf hb hS hA f_en hm fr_EP0 (by simp) (sl_of (by simpa using hv))⟩⟩
    · show (Kit.g0 F m0 4).toNat = _
      rw [show Kit.g0 F m0 4 = reg m0 .rsi from hA.fixed.regs .rsi, hn]
    · show BinOp.apply .add .W64 (Kit.g0 F m0 5) (BitVec.ofNat 64 32) = _
      rw [e5]; exact addR rfl
    · show (UnOp.apply .trunc .W32 (Kit.g0 F m0 8)).toNat ≤ L
      rw [e8]; exact hL
    · show (UnOp.apply .trunc .W32 (Kit.g0 F m0 8)).toNat < _
      rw [e8]; exact Nat.mod_lt _ (by decide)
    · show Kit.g0 F m0 9 = 0 ∨ Kit.g0 F m0 9 ≠ 0 ∧ (Kit.g0 F m0 9, 32) ∈ rm
      rw [show Kit.g0 F m0 9 = reg m0 .r9 from hA.fixed.regs .r9]; exact hanc
  · have h1 : (!CmpOp.apply .ult .W64 (Kit.g0 F m0 4) (BitVec.ofNat 64 33)) = false := hc.1
    rw [show Kit.g0 F m0 4 = reg m0 .rsi from hA.fixed.regs .rsi, ultN hn (toN (by decide)),
      Bool.not_eq_false', decide_eq_true_eq] at h1
    omega

/-- **The loop's head**: the limit `0`, the median of three entries, or `median3_rec` on the runs of
`n / 8` entries at them. -/
theorem lp_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0)
    (h14 : xs.length ≤ 2 ^ 14) {Sm : Nat} (hmed : ∀ σ (ys : List Ent) v, 0 < L → Spec (Kraken.label! med3Label)
      (fun m => Median3Pre rt Sm σ EntAt 32 ys v m ∧ (reg m .rcx).toNat < 8 ^ 4)
      (fun m m' => Median3Post rt Sm σ 32 ys.length v m m' ∧ HoleKept m m' ∧ Kept m.dmem m'.dmem)) (hSm : 0 < L → Sm + F ≤ S)
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) lp (Kit.Pq F rt σ S m0 lp (PLp m0 xs rm L A cur B)) g st) :
    Eventually (step1 Host.exe) (fun s => AtQ rt σ S m0 k dr (PLp m0 xs rm L A cur B) s ∨
      AtQ rt σ S m0 k md (PMd m0 xs rm L A cur B) s ∨ AtQ rt σ S m0 k m3 (PM3 m0 xs rm L A cur B) s) st := by
  obtain ⟨-, -, -, -, -, hlc, hsl⟩ := hA.p
  have hl := hlc.size
  have hend := hb.v_end
  have hbig := hlc.big
  have e18 := c_lp.got hA
  -- the runs
  have eq8 : BinOp.apply .shr .W64 (g 21) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (cur.length / 8) := by
    rw [Median3K.shr3, hlc.len]
  have eB : cB.eval (lp.envAt k g st.data) = Vo m0 (32 * (A.length + 4 * (cur.length / 8))) := by
    show BinOp.apply .add .W64 (g 20) (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (g 21) (BitVec.ofNat 64 3))
      (BitVec.ofNat 64 7)) = _
    rw [eq8, Median3K.shl_ofNat _ _ 128 (by decide) (by decide), hlc.adr]
    exact addR (by omega)
  have eC : cC.eval (lp.envAt k g st.data) = Vo m0 (32 * (A.length + 7 * (cur.length / 8))) := by
    show BinOp.apply .add .W64 (g 20) (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (g 21) (BitVec.ofNat 64 3))
      (BitVec.ofNat 64 224)) = _
    rw [eq8, Median3K.mul_ofNat, hlc.adr]
    exact addR (by omega)
  have hz : ∀ {b}, CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (g 22) (g 22)) (BitVec.ofNat 64 0) = b →
      b = decide ((g 22).toNat = 0) := fun h => by rw [← h, lim_zero hlc.l32]
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wLp ⟨trivial, rfl, trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ (.inl ?_), fun s ⟨hm, hc, hpc⟩ => Eventually.mono ?_ fun _ h => .inr (.inr h),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl ?_)), trivial⟩
  · exact ⟨_, leafN hb hS c_lp.frame e18 c_dr hA hm hpc okLpDr rfl
      ⟨hlc.ghost rfl rfl rfl rfl rfl, sl_leaf hb hS hA c_lp.frame hm fr_Lp0 hl hsl⟩⟩
  · -- `median3_rec`
    have h0 : (g 22).toNat ≠ 0 := of_decide_eq_false (hz hc.2.1).symm
    have hL : 0 < L := by have := hlc.lim; omega
    obtain ⟨c0, c1, c2, c3, c4⟩ := wLp_call
    obtain ⟨hww, -⟩ := Kit.ww_of_callOk2 okLpM3
    obtain ⟨hrt, hdf1, hrsp, hk01⟩ := callee_pre hb hS (hSm hL) c_lp hA hm hww c0
    have hsl1 : Sl m0 s.data.dmem A cur B := hsl.keep hl fun o ho =>
      Kit.vs_leaf hb hS hA c_lp.frame rfl hm hww (v_vs hb ho)
    have hwin : InVS m0 xs (g 20, 32 * cur.length) := by rw [hlc.adr]; exact v_win hb (by omega)
    have hrcx : (reg s.data .rcx).toNat = cur.length / 8 := by
      rw [show reg s.data .rcx = _ from hm.regs .rcx _ c4]
      show (BinOp.apply .shr .W64 (g 21) (BitVec.ofNat 64 3)).toNat = _
      rw [eq8, toN (by omega)]
    have hPc : Median3Pre rt Sm σ EntAt 32 cur (g 20) s.data := by
      refine ⟨hrt, by rw [hlc.adr]; exact hsl1.2.1, by rw [hrcx]; omega, fun p hp => ?_, ?_,
        Kit.callee_regions hb hrsp (hSm hL) (fun y hy => by
          rw [List.mem_singleton] at hy; subst hy; exact (Kit.InVS.ok hb hwin).1) (List.pairwise_singleton _ _), hdf1⟩
      · rw [hrcx]
        have e : ∀ j, Vo m0 (32 * (A.length + j)) = off (g 20) (32 * j) := fun j => by
          rw [hlc.adr, off, addr_add, Nat.mul_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by omega, (show reg s.data .rdi = g 20 from hm.regs .rdi _ c1).trans (at_zero _).symm⟩
        · exact ⟨4 * (cur.length / 8), by omega,
            (show reg s.data .rsi = _ from hm.regs .rsi _ c2).trans (eB.trans (e _))⟩
        · exact ⟨7 * (cur.length / 8), by omega,
            (show reg s.data .rdx = _ from hm.regs .rdx _ c3).trans (eC.trans (e _))⟩
      · rw [hlc.adr, v_toNat hb (by omega)]; omega
    obtain ⟨hreg, hba⟩ := win_regs hb c_m3.rs c_m3.ro c_m3.born (g := gOf [] (lp.envAt k g st.data))
      (Kit.base17 hA) e18 (fun w hw => by cases hw) List.Pairwise.nil
    refine Eventually.mono (Kit.call_at (Stp := fun _ => False) hb hS (hSm hL) hA c_lp.frame c_m3.frame (by decide)
      rfl hm hrsp hpc (Qc := fun m m' => Median3Post rt Sm σ 32 cur.length (g 20) m m' ∧ HoleKept m m' ∧ Kept m.dmem m'.dmem)
      (fun m h => (hmed σ cur (g 20) hL m h).mono fun _ h => .inl h) ⟨hPc, by rw [hrcx]; omega⟩ rfl okLpM3
      (G := fun _ => False)
      (fun _ h => h.elim) (fun r b n hr hbn => by cases hbn) (fun a ⟨q, hq, _⟩ => by cases hq)
      (fun d2 ⟨⟨h1, _, h3⟩, h4⟩ => ⟨h1, h3, h4⟩) hreg hba (fun _ _ q hq => by cases hq) ?_)
      fun _ h => h.elim id False.elim
    intro d2 ⟨⟨_, ⟨pp, hpp, hrax⟩, _⟩, _⟩ _ hso
    refine ⟨hlc.ghost rfl rfl rfl rfl rfl, hsl1.keep hl fun o ho =>
      vs_call hb (hSm hL) hrsp hk01 hso (v_vs hb ho) id, h0, pp, hpp, hrax.trans ?_⟩
    rw [hlc.adr, off, addr_add, Nat.mul_add]
  · -- the median of three
    have h0 : (g 22).toNat ≠ 0 := of_decide_eq_false (hz hc.2.1).symm
    have a0 : gOf σMd (lp.envAt k g st.data) 20 = Vo m0 (32 * A.length) := hlc.adr
    have a1 : gOf σMd (lp.envAt k g st.data) 25 = _ := eB
    have a2 : gOf σMd (lp.envAt k g st.data) 26 = _ := eC
    refine ⟨_, leafQ hb hS c_lp.frame e18 c_md hA hm hpc okLpMd rfl (fun w hw => ?_) ?_
      ⟨al0 rfl rfl, al0 rfl rfl, al0 rfl rfl, trivial⟩
      ⟨hlc.ghost rfl rfl rfl rfl rfl, sl_leaf hb hS hA c_lp.frame hm fr_Lp2 hl hsl, h0, eB, eC⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨by decide, by rw [a0]; exact v_win hb (by omega)⟩
      · exact ⟨by decide, by rw [a1]; exact v_win hb (by omega)⟩
      · exact ⟨by decide, by rw [a2]; exact v_win hb (by omega)⟩
    · refine List.pairwise_cons.mpr ⟨fun w hw => ?_, List.pairwise_pair.mpr ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · show Apart (gOf σMd _ 20) 32 (gOf σMd _ 25) 32
          rw [a0, a1]; exact vv_apart hb (.inl (by omega)) (by omega) (by omega)
        · show Apart (gOf σMd _ 20) 32 (gOf σMd _ 26) 32
          rw [a0, a2]; exact vv_apart hb (.inl (by omega)) (by omega) (by omega)
      · show Apart (gOf σMd _ 25) 32 (gOf σMd _ 26) 32
        rw [a1, a2]; exact vv_apart hb (.inl (by omega)) (by omega) (by omega)

/-- **The limit `0`**: eager `drift::sort` on `cur`; to the return. -/
theorem dr_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) (h14 : xs.length ≤ 2 ^ 14)
    (hK : xs.length ≤ Kn m0) {Sd : Nat} (hdr : DriftSpec rt Sd true) (hSd : Sd + F ≤ S)
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) dr (Kit.Pq F rt σ S m0 dr (PLp m0 xs rm L A cur B)) g st) :
    Eventually (step1 Host.exe) (AtQ rt σ S m0 k x (fun _ d => ∃ ys, ys.Perm xs ∧
      ElemsAt EntAt 32 d.dmem (reg m0 .rdi) ys)) st := by
  obtain ⟨-, -, -, -, -, hlc, hsl⟩ := hA.p
  have hl := hlc.size
  have hend := hb.v_end
  have hbig := hlc.big
  have hK' : xs.length ≤ (reg m0 .rcx).toNat := hK
  -- the return's cut from the call's
  have fin : ∀ {s}, AtQ rt σ S m0 k dc (fun _ d => ∃ ys, ys.Perm xs ∧ ElemsAt EntAt 32 d.dmem (reg m0 .rdi) ys) s →
      Eventually (step1 Host.exe) (AtQ rt σ S m0 k x (fun _ d => ∃ ys, ys.Perm xs ∧
        ElemsAt EntAt 32 d.dmem (reg m0 .rdi) ys)) s := fun ⟨g', hB⟩ => by
    obtain ⟨-, -, -, -, -, ys, hperm, hv⟩ := hB.p
    refine At2.walk hp hB (cuts := cutsP) (jt := jumpTable code) wDc ⟨trivial, trivial⟩
      ⟨fun s ⟨hm, _, hpc⟩ => .done _ ⟨_, leafN hb hS c_dc.frame (c_dc.got hB) c_x hB hm hpc okDcX rfl
        ⟨ys, hperm, ?_⟩⟩, trivial⟩
    exact Kit.v_leaf hb hS hB c_dc.frame rfl hm (Kit.ww_of_edgeOkF okDcX).1 hperm.length_eq hv
  refine Eventually.bind ?_ fun _ h => fin h
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wDr ⟨rfl, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := wDr_call
  obtain ⟨hww, -⟩ := Kit.ww_of_callOk2 okDrDc
  obtain ⟨hrt, hdf1, hrsp, hk01⟩ := callee_pre hb hS hSd c_dr hA hm hww c0
  have hsl1 : Sl m0 s.data.dmem A cur B := hsl.keep hl fun o ho =>
    Kit.vs_leaf hb hS hA c_dr.frame rfl hm hww (v_vs hb ho)
  have hrdi : reg s.data .rdi = Vo m0 (32 * A.length) := (hm.regs .rdi _ c1).trans hlc.adr
  have hrsi : (reg s.data .rsi).toNat = cur.length := by
    rw [show reg s.data .rsi = g 21 from hm.regs .rsi _ c2]; exact hlc.len
  have hrdx : reg s.data .rdx = reg m0 .rdx := (hm.regs .rdx _ c3).trans (hA.fixed.regs .rdx)
  have hrcx : reg s.data .rcx = reg m0 .rcx := (hm.regs .rcx _ c4).trans (hA.fixed.regs .rcx)
  have hr8 : reg s.data .r8 = BitVec.ofNat 64 1 := hm.regs .r8 _ c5
  have hwin : InVS m0 xs (Vo m0 (32 * A.length), 32 * cur.length) := v_win hb (by omega)
  have hscr : InVS m0 xs (reg m0 .rdx, 32 * Kn m0) := .inr ⟨le_rfl, le_rfl⟩
  refine sort_call hb hS (by omega) hSd (Pc := DriftPre rt Sd σ true cur) (hdr σ cur) c_dr c_dc hA hm c0 hpc rfl
    okDrDc rfl hsl1 hl hrdi hrdx hrcx ?_ fun d2 M' hM' h2 => ⟨A ++ M' ++ B,
      ((hM'.append_left A).append_right B).trans hlc.perm, h2.all⟩
  refine ⟨hrt, (by call_rule hdf1), by rw [hrdi]; exact hsl1.2.1, hrsi, by omega, by omega,
    by rw [hrdx, hrcx]; exact fun i hi => hk01 _ (hb.2.2.2.1 i hi), by rw [hrcx]; omega, by rw [hrcx]; omega,
    fun _ => by rw [hr8]; decide, ?_, by rw [hrdi, v_toNat hb (by omega)]; omega⟩
  rw [hrdi, hrdx, hrcx]
  exact Kit.callee_regions hb hrsp hSd (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact (Kit.InVS.ok hb hwin).1
      · exact (Kit.InVS.ok hb hscr).1)
    (List.pairwise_pair.mpr (by
      have := vt_disj hb (a := 32 * A.length) (n := 32 * cur.length) (b := 0) (n' := 32 * Kn m0) (by omega)
        (by omega) (by omega)
      rwa [to0] at this))

omit [Host] in
/-- A choice among ghosts is one of them. -/
theorem pickV_eval [Kraken.Labels] (E : Env) (js : List Nat) :
    ∀ y : Sym, pickV js y = true → ∃ j ∈ js, y.eval E = E.vars j
  | .var j, h => ⟨j, List.contains_iff_mem.mp h, rfl⟩
  | .ite c a b, h => by
    simp only [pickV, Bool.and_eq_true] at h
    simp only [Sym.eval]
    split
    · exact pickV_eval E js a h.1
    · exact pickV_eval E js b h.2
  | .lit _, h | .reg _, h | .ptr _ _, h | .label _, h | .load .., h | .loadx .., h | .retAddr, h | .vreg .., h
  | .bin .., h | .un .., h | .tern .., h => by simp [pickV] at h

/-- **The median of three entries**: the pivot. -/
theorem md_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0)
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) md (Kit.Pq F rt σ S m0 md (PMd m0 xs rm L A cur B)) g st) :
    Eventually (step1 Host.exe) (AtQ rt σ S m0 k pk (PPk m0 xs rm L A cur B)) st := by
  obtain ⟨-, -, -, -, -, hlc, hsl, h0, e25, e26⟩ := hA.p
  have hl := hlc.size
  have hbig := hlc.big
  obtain ⟨pp, hpp, e27⟩ : ∃ pp < cur.length, gOf σMp (md.envAt k g st.data) 27 = Vo m0 (32 * (A.length + pp)) := by
    obtain ⟨j, hj, e⟩ := pickV_eval (md.envAt k g st.data) _ _ wMd_pick
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact ⟨0, by omega, (show gOf σMp _ 27 = _ from e).trans hlc.adr⟩
    · exact ⟨_, by omega, (show gOf σMp _ 27 = _ from e).trans e25⟩
    · exact ⟨_, by omega, (show gOf σMp _ 27 = _ from e).trans e26⟩
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wMd ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  exact ⟨_, leafQ hb hS c_md.frame (c_md.got hA) c_pk hA hm hpc okMdPk rfl
    (fun w hw => by
      rw [List.mem_singleton] at hw; subst hw
      exact ⟨by decide, by rw [e27]; exact v_win hb (by omega)⟩) (List.pairwise_singleton _ _) ⟨al0 rfl rfl, trivial⟩
    ⟨hlc.ghost rfl rfl rfl rfl rfl, sl_leaf hb hS hA c_md.frame hm fr_Md0 hl hsl, h0, pp, hpp, e27⟩⟩

/-- **After `median3_rec`**: the pivot. -/
theorem m3_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0)
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) m3 (Kit.Pq F rt σ S m0 m3 (PM3 m0 xs rm L A cur B)) g st) :
    Eventually (step1 Host.exe) (AtQ rt σ S m0 k pk (PPk m0 xs rm L A cur B)) st := by
  obtain ⟨-, -, -, -, -, hlc, hsl, h0, pp, hpp, hrax⟩ := hA.p
  have hl := hlc.size
  have e27 : gOf σM3 (m3.envAt k g st.data) 27 = Vo m0 (32 * (A.length + pp)) := hrax
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wM3 ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  exact ⟨_, leafQ hb hS c_m3.frame (c_m3.got hA) c_pk hA hm hpc okM3Pk rfl
    (fun w hw => by
      rw [List.mem_singleton] at hw; subst hw
      exact ⟨by decide, by rw [e27]; exact v_win hb (by omega)⟩) (List.pairwise_singleton _ _) ⟨al0 rfl rfl, trivial⟩
    ⟨hlc.ghost rfl rfl rfl rfl rfl, sl_leaf hb hS hA c_m3.frame hm fr_M30 hl hsl, h0, pp, hpp, e27⟩⟩

/-- **The regions at `an`**: the ancestor pivot, read only, and the pivot. -/
theorem an_regs (hb : Base rt S σ xs rm m0) {g' : Nat → BitVec 64} (e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 F)
    (e18 : g' 18 = gotAddr "memcpy") (h23 : (g' 23, 32) ∈ rm) (h27 : InVS m0 xs (g' 27, 32)) :
    RegsOk F σ S m0 an g' ∧ BornApart an g' := by
  refine ⟨fun r b n hbr => ?_, fun r r2 b b2 n n2 hne hr hr2 _ _ => ?_⟩
  · rw [Cut.regions_get] at hbr
    match r, hbr with
    | 0, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e17]; exact Kit.frame_regionOk (by decide) (by decide)
    | 1, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e18]; exact Kit.got_ok hb (by decide) (by decide)
    | 2, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      exact Kit.mine_ok hb h23 (show 0 < 32 by decide) (by decide) (by decide)
    | 3, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      exact win_ok hb h27 (by decide) (by decide) (by decide)
    | r + 4, hbr => cases hbr
  · rw [show an.born = [3] from rfl, List.mem_singleton] at hr hr2
    omega

/-- **The pivot**: its index and the limit less one; the first partition, or, with an ancestor pivot, the
comparison with it. -/
theorem pk_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) (h14 : xs.length ≤ 2 ^ 14)
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) pk (Kit.Pq F rt σ S m0 pk (PPk m0 xs rm L A cur B)) g st) :
    Eventually (step1 Host.exe) (fun s => 0 < L ∧ (AtQ rt σ S m0 k p0 (PP0 m0 xs rm (L - 1) A cur B) s ∨
      AtQ rt σ S m0 k an (PAn m0 xs rm (L - 1) A cur B) s)) st := by
  obtain ⟨-, -, -, -, -, hlc, hsl, h0, pp, hpp, e27⟩ := hA.p
  have hl := hlc.size
  have hlim := hlc.lim
  have e17 := Kit.base17 hA
  have e18 := c_pk.got hA
  have hdec := lim_dec hlc.l32 h0
  have hidx : (BinOp.apply .shr .W64 (BinOp.apply .sub .W64 (g 27) (g 20)) (BitVec.ofNat 64 5)).toNat = pp := by
    rw [e27, hlc.adr, dist (c := 32 * pp) (by omega),
      ProverAsm.Model.Sort.Drift.shr_ofNat (by omega) (by decide), toN (by omega)]
    omega
  have hlc' : LoopC m0 xs rm (L - 1) A cur B (gOf σPk (pk.envAt k g st.data)) :=
    { perm := hlc.perm, adr := hlc.adr, len := hlc.len, adr1 := hlc.adr1, big := hlc.big, anc := hlc.anc
      lim := by
        show (BinOp.apply .sub .W32 (g 22) (BitVec.ofNat 64 1)).toNat ≤ _
        rw [hdec]; omega
      l32 := by
        show (BinOp.apply .sub .W32 (g 22) (BitVec.ofNat 64 1)).toNat < _
        rw [hdec]; have := hlc.l32; omega }
  have hpv : Piv m0 A cur pp (gOf σPk (pk.envAt k g st.data)) := ⟨hpp, e27, hidx⟩
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wPk ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ ⟨by omega, .inl ?_⟩,
      fun s ⟨hm, hc, hpc⟩ => .done _ ⟨by omega, .inr ?_⟩, trivial⟩
  · exact ⟨_, leafN hb hS c_pk.frame e18 c_p0 hA hm hpc okPkP0 rfl
      ⟨hlc', sl_leaf hb hS hA c_pk.frame hm fr_Pk0 hl hsl, pp, hpv⟩⟩
  · have h1 : CmpOp.apply .eq .W64 (g 23) (BitVec.ofNat 64 0) = false := hc.1
    have h23 : (g 23, 32) ∈ rm := hlc.anc.elim (fun h => by
      rw [h, eqN (i := 0) (j := 0) rfl rfl] at h1; cases h1) And.right
    obtain ⟨hreg, hba⟩ := an_regs hb (g' := gOf σPk (pk.envAt k g st.data)) e17 e18 h23
      (by rw [hpv.adr]; exact v_win hb (by omega))
    refine ⟨_, Kit.next_at hb hS hA c_pk.frame f_an (by decide) hm hpc okPkAn hreg hba (fun q hq => ?_)
      (fun q hq => by cases hq) ⟨⟨hlc', sl_leaf hb hS hA c_pk.frame hm fr_Pk0 hl hsl, pp, hpv⟩, h23⟩⟩
    have hq' : q ∈ [(Sym.var 23, 2, (0 : Int)), (Sym.var 27, 3, 0)] := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · exact al0 rfl rfl
    · exact al0 rfl rfl

/-- **The ancestor pivot**: not below the pivot, the equal partition, else the first one. -/
theorem an_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0)
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) an (Kit.Pq F rt σ S m0 an (PAn m0 xs rm L A cur B)) g st) :
    Eventually (step1 Host.exe) (fun s => AtQ rt σ S m0 k p0 (PP0 m0 xs rm L A cur B) s ∨
      AtQ rt σ S m0 k e0 (PP0 m0 xs rm L A cur B) s) st := by
  obtain ⟨-, -, -, -, -, ⟨hlc, hsl, pp, hpv⟩, -⟩ := hA.p
  have hl := hlc.size
  have e18 : g 18 = gotAddr "memcpy" := got_at hA rfl rfl
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wAn ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ (.inr ?_), fun s ⟨hm, _, hpc⟩ => .done _ (.inl ?_), trivial⟩
  · exact ⟨_, leafN hb hS f_an e18 c_e0 hA hm hpc okAnE0 rfl
      ⟨hlc.ghost rfl rfl rfl rfl rfl, sl_leaf hb hS hA f_an hm fr_An0 hl hsl, pp, hpv.ghost rfl rfl⟩⟩
  · exact ⟨_, leafN hb hS f_an e18 c_p0 hA hm hpc okAnP0 rfl
      ⟨hlc.ghost rfl rfl rfl rfl rfl, sl_leaf hb hS hA f_an hm fr_An0 hl hsl, pp, hpv.ghost rfl rfl⟩⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part
