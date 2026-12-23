module

public import ProverAsm.Bus.X64.LeaveGroups.Post

/-!
# `leave_groups`' frees, cut by cut

From `fr` (`Inp.frees`): `free` of the old rows' buffer unless its capacity is `0` (`fr`, `f1`), the new rows'
`Vec` stored and `free` of the groups' buffer (`f2`, `f2r`), the empty `Vec`s stored and `free` of the spare
buffer (`f3`, `f3r`), then the return (`Inp.f_exit`, `Inp.post`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
  {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
variable (I : Inp rt S σ0 ly b m0)
include I

/-- **A free's `ret` leaf**: storing the state's words `w` to `9`, the contract's return. -/
theorem Inp.f_exit (hS : 256 ≤ S) {A : Cut2} {s w : Nat}
    (hA : AtF k S σ0 m0 b A (PF rt σ0 m0 ly b s w) g st) (hstd : StdL A = true) {Sy : SState}
    {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data))) {L : List (Nat × Nat × Nat)}
    (hok : exitOk 256 A.toCut Sy (.var 16) L = true) {dh lo : Nat}
    (hd : ∀ q ∈ A.dirty, q = (0, 0, 256) ∨ q = (1, 0, dh)) (hdh : dh ≤ 72)
    (hL : ∀ q ∈ L, q = (0, 0, 256) ∨ q = (1, lo, 72)) (hlo : 8 * w ≤ lo) (hlh : lo ≤ 72)
    (hst : stored Sy w 9 = true) : Done rt S σ0 ly b m0 st' := by
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hok
  have hwi : writesWithin Sy L = true := by simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  have hP := I.pf_leaf hS hA hstd hm hwi hL hlo hlh (by decide +kernel) le_rfl hst
  refine .inl ⟨e1, e2, I.post hS hP e3 (e4.mono fun a h ↦ ?_)⟩
  rcases h with h | h | h | h
  · rcases inLim_append.mp h with h | h
    · rcases I.lim_F hS hA hstd (lo := 0) (by omega) hd h with h | ⟨i, -, hi, he⟩
      · exact .inl h
      · exact .inr (.inl ⟨i, by omega, he⟩)
    · rcases I.lim_F hS hA hstd (by decide) hL h with h | ⟨i, -, hi, he⟩
      · exact .inl h
      · exact .inr (.inl ⟨i, hi, he⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

/-- **`fr`**: `free` of the old rows' buffer, to `f1`, or none, to `f2`. -/
theorem Inp.fr_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 256 ≤ S)
    (hA : AtF k S σ0 m0 b fr (PF rt σ0 m0 ly b 0 0) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtF k S σ0 m0 b f1 (PF rt σ0 m0 ly b 1 0) g' st') ∨
      ∃ g', AtF k S σ0 m0 b f2 (PF rt σ0 m0 ly b 1 0) g' st') st := by
  have hS : 256 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wFr ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ (.inr ?_), fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · obtain ⟨g', h⟩ := I.f_next hS hA (by decide +kernel) (B := f2) hm hpc fr_f2 (lo := 0) (hi := 0)
      (by decide +kernel) le_rfl le_rfl
      (by decide +kernel) (by decide +kernel) rfl rfl rfl (j := 0) (by decide +kernel) (stored_nil _ _)
    exact ⟨g', h.skip⟩
  · have hl := I.f_load hS hA (by decide +kernel) (lo := 0) (by decide +kernel) (by decide +kernel)
      (o := 0) le_rfl (by decide +kernel)
      (by rw [show off (reg m0 .rdi) 0 = reg m0 .rdi from BitVec.add_zero _]; exact I.bufs.1)
    have hn := cap_pos hl I.bufs.1.1 hc.1
    have hrdi : reg st1.data .rdi = b.vp := by
      refine (hm.regs .rdi (.load 1 8 8) fr_rdi).trans ?_
      show (fr.envAt k g st.data).load 1 8 8 = _
      rw [I.f_load hS hA (by decide +kernel) (lo := 0) (by decide +kernel) (by decide +kernel) (o := 8)
        (by decide +kernel) (by decide +kernel) I.bufs.2.1]
      simp
    exact (I.f_free hfree hSr hA (by decide +kernel) rfl (B := f1) hm hpc fr_call (lo := 0) (hi := 0)
      (by decide +kernel) le_rfl le_rfl
      (by decide +kernel) (by decide +kernel) rfl rfl rfl (j := 0) (by decide +kernel) (stored_nil _ _)
        (s := 0) rfl (by omega) hrdi
      (f_rsp hA (by decide +kernel) hm fr_rsp)).mono fun _ h ↦ .inl h

/-- **`f1`**: to `f2`. -/
theorem Inp.f1_step (hp : Placed code k) (hS : 256 ≤ S) (hA : AtF k S σ0 m0 b f1 (PF rt σ0 m0 ly b 1 0) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtF k S σ0 m0 b f2 (PF rt σ0 m0 ly b 1 0) g' st') st :=
  At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF1 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ (I.f_next hS hA (by decide +kernel) (B := f2) hm hpc f1_f2 (lo := 0) (hi := 0)
      (by decide +kernel)
      le_rfl le_rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl (j := 0) (by decide +kernel)
        (stored_nil _ _)), trivial⟩

/-- **`f2`**: the new rows' `Vec` stored; `free` of the groups' buffer, to `f2r`, or none, to `f3`. -/
theorem Inp.f2_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 256 ≤ S)
    (hA : AtF k S σ0 m0 b f2 (PF rt σ0 m0 ly b 1 0) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtF k S σ0 m0 b f2r (PF rt σ0 m0 ly b 2 3) g' st') ∨
      ∃ g', AtF k S σ0 m0 b f3 (PF rt σ0 m0 ly b 2 3) g' st') st := by
  have hS : 256 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF2 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ (.inr ?_), fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · obtain ⟨g', h⟩ := I.f_next hS hA (by decide +kernel) (B := f3) hm hpc f2_f3 (lo := 0) (hi := 24)
      (by decide +kernel) le_rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (j := 3) (by decide +kernel) f2_st0
    exact ⟨g', h.skip⟩
  · have hl := I.f_load hS hA (by decide +kernel) (lo := 0) (by decide +kernel) (by decide +kernel) (o := 24)
      (by decide +kernel) (by decide +kernel)
      I.bufs.2.2.1
    have hn := cap_pos hl I.bufs.2.2.1.1 hc.1
    have hrdi : reg st1.data .rdi = b.gp := (hm.regs .rdi (.var 23) f2_rdi).trans hA.p.2.1.2.1
    exact (I.f_free hfree hSr hA (by decide +kernel) rfl (B := f2r) hm hpc f2_call (lo := 0) (hi := 24)
      (by decide +kernel) le_rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (j := 3) (by decide +kernel) f2_st1
        (s := 1) rfl
      (by omega) hrdi (f_rsp hA (by decide +kernel) hm f2_rsp)).mono fun _ h ↦ .inl h

/-- **`f2r`**: to `f3`. -/
theorem Inp.f2r_step (hp : Placed code k) (hS : 256 ≤ S) (hA : AtF k S σ0 m0 b f2r (PF rt σ0 m0 ly b 2 3) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtF k S σ0 m0 b f3 (PF rt σ0 m0 ly b 2 3) g' st') st :=
  At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF2r ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ (I.f_next hS hA (by decide +kernel) (B := f3) hm hpc f2r_f3 (lo := 24)
      (hi := 24) (by decide +kernel)
      le_rfl le_rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl (j := 3) (by decide +kernel)
        (stored_nil _ _)), trivial⟩

/-- **`f3`**: the empty groups' `Vec` stored; `free` of the spare buffer, to `f3r`, or none, the return. -/
theorem Inp.f3_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 256 ≤ S)
    (hA : AtF k S σ0 m0 b f3 (PF rt σ0 m0 ly b 2 3) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Done rt S σ0 ly b m0 st' ∨
      ∃ g', AtF k S σ0 m0 b f3r (PF rt σ0 m0 ly b 3 6) g' st') st := by
  have hS : 256 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF3 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ (.inl (I.f_exit hS hA (by decide +kernel) hm hpc f3_exit (dh := 24)
    (lo := 24) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) f3_st0)), fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hl := I.f_load hS hA (by decide +kernel) (lo := 24) (by decide +kernel) (by decide +kernel) (o := 48)
    (by decide +kernel) (by decide +kernel)
    I.bufs.2.2.2.2.1
  have hn := cap_pos hl I.bufs.2.2.2.2.1.1 hc.1
  have hrdi : reg st1.data .rdi = b.sp := by
    refine (hm.regs .rdi (.load 1 56 8) f3_rdi).trans ?_
    show (f3.envAt k g st.data).load 1 56 8 = _
    rw [I.f_load hS hA (by decide +kernel) (lo := 24) (by decide +kernel) (by decide +kernel) (o := 56)
      (by decide +kernel) (by decide +kernel)
      I.bufs.2.2.2.2.2.1]
    simp
  exact (I.f_free hfree hSr hA (by decide +kernel) rfl (B := f3r) hm hpc f3_call (lo := 24) (hi := 48)
    (by decide +kernel) le_rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (j := 6) (by decide +kernel) f3_st1
      (s := 2) rfl
    (by omega) hrdi (f_rsp hA (by decide +kernel) hm f3_rsp)).mono fun _ h ↦ .inr h

/-- **`f3r`**: the empty spare's `Vec` stored, the return. -/
theorem Inp.f3r_step (hp : Placed code k) (hS : 256 ≤ S) (hA : AtF k S σ0 m0 b f3r (PF rt σ0 m0 ly b 3 6) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 ly b m0) st :=
  At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF3r ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ (I.f_exit hS hA (by decide +kernel) hm hpc f3r_exit (dh := 48) (lo := 48)
      (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) f3r_st0), trivial⟩

/-- **The frees**, from `fr` to the return. -/
theorem Inp.frees (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 256 ≤ S)
    (hA : AtL k S σ0 m0 fr (PFr rt σ0 m0 ly b) g st) : Eventually (step1 Host.exe) (Done rt S σ0 ly b m0) st := by
  have hS : 256 ≤ S := by omega
  have f3 : ∀ st g, AtF k S σ0 m0 b f3 (PF rt σ0 m0 ly b 2 3) g st →
      Eventually (step1 Host.exe) (Done rt S σ0 ly b m0) st := fun st g h ↦
    (I.f3_step hp hfree hSr h).bind fun _ h ↦ h.elim (.done _) fun ⟨_, h⟩ ↦ I.f3r_step hp hS h
  have f2 : ∀ st g, AtF k S σ0 m0 b f2 (PF rt σ0 m0 ly b 1 0) g st →
      Eventually (step1 Host.exe) (Done rt S σ0 ly b m0) st := fun st g h ↦
    (I.f2_step hp hfree hSr h).bind fun _ h ↦ h.elim
      (fun ⟨_, h⟩ ↦ (I.f2r_step hp hS h).bind fun _ ⟨_, h⟩ ↦ f3 _ _ h) fun ⟨_, h⟩ ↦ f3 _ _ h
  exact (I.fr_step hp hfree hSr (I.fr_at hS hA)).bind fun _ h ↦ h.elim
    (fun ⟨_, h⟩ ↦ (I.f1_step hp hS h).bind fun _ ⟨_, h⟩ ↦ f2 _ _ h) fun ⟨_, h⟩ ↦ f2 _ _ h

end

end

end ProverAsm.Bus.X64.LeaveGroups
