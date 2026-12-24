module

public import ProverAsm.Bus.X64.LayoutOf.Drops.Flushes.Start
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Drops.Flushes.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFlushesFlushes

/-!
# `drop_glue::<Flushes>`: a row's forms

At a row loop's head (`hd sd`) the row's forms are dropped (`drop_glue::<[Form]>`, `DropFormsSpec`):
the row `i`, a `Vec<Form>` in the side's buffer, its slice inside its own buffer, its trees among the
live blocks. After the call (`dr sd`) the trees are freed (`hd_gen`, `hd0_step`, `hd1_step`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.Drops.Flushes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (envAt_vars gOf_some gOf_cut)
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutFlushesFlushes

set_option Elab.async false

@[expose] public section

sym_walk wHd0 := run code (jumpTable code) cuts (hd 0).i (hd 0).S
sym_walk wHd1 := run code (jumpTable code) cuts (hd 1).i (hd 1).S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {f : FlushesRs} {s : FlushesShape}
  {m0 : MachineData}

/-- **A cut of the table**, by its node and facts. -/
theorem at_node {j : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {x : MachineState} (hn : node j = c) (hf : fact rt σ0 m0 f s j = P) (hA : AtF k m0 S σ0 s c P g x) :
    AtF k m0 S σ0 s (node j) (fact rt σ0 m0 f s j) g x := by
  rw [hn, hf]; exact hA

omit [Host] in
/-- The side's buffer's block is live at its rows. -/
theorem buf_live (s : FlushesShape) (sd i : Nat) : (side s sd).buf.block 24 ⊆ liveRow s sd i :=
  fun _ hb => List.mem_append_left _ (List.mem_append_right _ hb)

omit [Host] in
theorem std_row {sd : Nat} (hsd : sd < 2) :
    Std 64 (hd sd) = true ∧ Std 64 (dr sd) = true ∧ Std 64 (fr sd) = true := by
  match sd, hsd with
  | 0, _ => exact ⟨by decide, by decide, by decide⟩
  | 1, _ => exact ⟨by decide, by decide, by decide⟩

omit [Host] in
theorem rs_row (sd : Nat) :
    (hd sd).rs = [(17, 72), (18, 8), (5, 48), (19, 24)] ∧ (dr sd).rs = [(17, 72), (18, 8), (5, 48), (19, 24)] ∧
      (fr sd).rs = [(17, 72), (18, 8), (5, 48), (19, 24)] := ⟨rfl, rfl, rfl⟩

/-- **A row cut's regions past the GOT slot**: the `Flushes`, the row in the side's buffer. -/
theorem regs_row (h : DropFlushesPre rt S σ0 f s m0) {c : Cut2} (hrs : c.rs = [(17, 72), (18, 8), (5, 48), (19, 24)])
    {g : Nat → BitVec 64} (h5 : g 5 = reg m0 .rdi) {sd i : Nat} (hsd : sd < 2) (hi : i < (rows f sd).length)
    (h19 : g 19 = off (side s sd).buf.ptr (24 * i)) {L : List (BitVec 64 × Nat)}
    (hL : (side s sd).buf.block 24 ⊆ L) : RegsIn [(reg m0 .rdi, 48)] L c g := by
  intro r b n hr hb
  rw [Cut.regions_get, hrs] at hb
  match r, hr, hb with
  | 2, _, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inl ⟨_, List.mem_singleton_self _, 0, by omega, by rw [h5]; simp⟩
  | 3, _, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inr (by rw [h19]; exact row_inside h hsd hi hL)
  | r + 4, _, hb => simp at hb

omit [Host] in
/-- The row's buffer's block and its forms' trees are among a row's head's live blocks. -/
theorem row_live (s : FlushesShape) (sd : Nat) {i : Nat} (hi : i < (side s sd).rows.length) :
    ((side s sd).rows[i]).blocks ⊆ liveRow s sd i := fun b hb => by
  unfold liveRow
  rw [rows_drop _ hi]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))

/-- **At a row loop's head**: the row's forms' drop. -/
theorem hd_gen (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (h : DropFlushesPre rt S σ0 f s m0) {sd : Nat} (hsd : sd < 2) {Sy : SState}
    (hw : run code (jumpTable code) cuts (hd sd).i (hd sd).S =
      some [⟨[], Sy, .call dropFormsLabel (dr sd).i⟩])
    (hret : (hd sd).ret = (dr sd).i) (hww : writesWithin Sy [(0, 0, 8)] = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.load 3 8 8))
    (hrsi : Sy.reg .rsi = some (.load 3 16 8))
    (hok : callOk2 [(22, .load 3 8 8)] [] [] (hd sd) (dr sd) 4 Sy [(0, 0, 8)] [] [] = true)
    (hcov : ((hd sd).dirty ++ [(0, 0, 8)] ++ []).all
      (covered [(22, .load 3 8 8)] (exOf [] []) (hd sd) (dr sd)) = true)
    {g : Nat → BitVec 64} {x : MachineState} (hA : AtF k m0 S σ0 s (hd sd) (PHd rt σ0 m0 f s sd) g x) :
    Next k rt S σ0 f s m0 (rowNode sd 0) g x := by
  have hS : 64 ≤ S := by omega
  obtain ⟨i, ⟨hil, h19, h20, h21⟩, hM⟩ := hA.p
  obtain ⟨hi', hfs⟩ := row_at h hsd hil
  obtain ⟨hcl, hc0⟩ := row_cap h hsd hil hi'
  have hpos := row_pos h hsd hil
  have hc := (std_row hsd).1
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  obtain ⟨-, w8, w16, -⟩ := hfs.1
  have l8 : ((hd sd).envAt k g x.data).load 3 8 8 = BitVec.ofNat 64 ((side s sd).rows[i]).buf.ptr.toNat :=
    load_row h hS hA hc rfl hsd hil h19 hM (buf_live s sd i) (by decide) w8
  have l16 : ((hd sd).envAt k g x.data).load 3 16 8 = BitVec.ofNat 64 ((rows f sd)[i]).length :=
    load_row h hS hA hc rfl hsd hil h19 hM (buf_live s sd i) (by decide) w16
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw
    ⟨by show (Host.addrOf (k + (hd sd).ret)).toBitVec = _; rw [hret], trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hrdi1 : reg st1.data .rdi = ((side s sd).rows[i]).buf.ptr := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; simp only [Sym.eval, l8, ptr_eval]
  have hrsi1 : (reg st1.data .rsi).toNat = ((rows f sd)[i]).length := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    simp only [Sym.eval, l16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt w16.1]
  have hL' : (side s sd).buf.block 24 ⊆ ((side s sd).rows[i]).buf.block 24 ++ liveRow s sd (i + 1) :=
    fun b hb => List.mem_append_right _ (buf_live s sd (i + 1) hb)
  refine Eventually.mono (call_step (pre_in h) hSr (by decide) hA hc hm hpc hww hrsp
    (live_split s sd hi') hM (regs_row h rfl h5 hsd hil h19 hL')
    (fun σ => hdrop σ (rows f sd)[i] ((side s sd).rows[i]).forms) (fun σ hcin hag hmine => ?_) rfl hok hcov
    rfl rfl (fun _ _ => fresh2_none (by simp [dr, mk])) (P' := PDr rt σ0 m0 f s sd) (fun d2 hM2 => ?_))
    fun st2 hA2 => .inr ⟨rowNode sd 1, _, at_node (node_row sd hsd).2.1 (fact_row sd hsd).2.1 hA2, ?_⟩
  · -- `drop_glue::<[Form]>`'s precondition
    have hblk := block_one hc0
    obtain ⟨hrt, hdf, -, hbl, hno, hdis⟩ := hcin [(((side s sd).rows[i]).buf.ptr, 24 * ((rows f sd)[i]).length)]
      (fun r hr => by
        rw [List.mem_singleton] at hr
        subst hr
        refine ⟨by simp only; omega, .inr ⟨_, List.mem_append_left _ (by rw [hblk]; exact List.mem_singleton_self _),
          0, by simp only; omega, by simp⟩⟩) (List.pairwise_singleton _ _)
    refine ⟨⟨hrt, hdf, hrsi1, hfs.2.1, fun j hj hj' => ?_, hbl, by rw [hrdi1]; exact hno,
      by rw [hrdi1]; exact hdis⟩, fun d2 hq => hq⟩
    rw [hrdi1]
    have hagL := hag.mono fun b hb => row_live s sd hi' hb
    exact (hfs.2.2 j hj hj').move
      (Same.of_agree (hagL.mono fun b hb => List.mem_append_left _ hb) fun t ht => Buf.inElem hcl hj ht)
      (hagL.mono fun b hb => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hj', hb⟩))
  · refine ⟨i, hi', ⟨hil, by rw [gOf_cut rfl]; exact h19, by rw [gOf_cut rfl]; exact h20,
      by rw [gOf_cut rfl]; exact h21⟩, by rw [gOf_some rfl]; simp only [Sym.eval, l8, ptr_eval], hM2⟩
  · rw [μ_row hsd 1 (by decide), μ_row hsd 0 (by decide), gOf_cut (j := 20) rfl]
    omega

theorem hd0_step (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (h : DropFlushesPre rt S σ0 f s m0) {g : Nat → BitVec 64} {x : MachineState}
    (hA : AtF k m0 S σ0 s (hd 0) (PHd rt σ0 m0 f s 0) g x) : Next k rt S σ0 f s m0 (rowNode 0 0) g x :=
  hd_gen hp hdrop hSr h (by decide) wHd0 rfl (by decide +kernel) rfl rfl rfl (by decide +kernel)
    (by decide +kernel) hA

theorem hd1_step (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (h : DropFlushesPre rt S σ0 f s m0) {g : Nat → BitVec 64} {x : MachineState}
    (hA : AtF k m0 S σ0 s (hd 1) (PHd rt σ0 m0 f s 1) g x) : Next k rt S σ0 f s m0 (rowNode 1 0) g x :=
  hd_gen hp hdrop hSr h (by decide) wHd1 rfl (by decide +kernel) rfl rfl rfl (by decide +kernel)
    (by decide +kernel) hA

end

end

end ProverAsm.Bus.X64.LayoutOf.Drops.Flushes
