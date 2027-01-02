module

public import ProverAsm.Bus.X64.LeafFns.Push.State
public import ProverAsm.Bus.X64.LeafFns.AddMain
import ProverAsm.Contract.Prove.ImageTransform
import all ProverAsm.Bus.X64.LeafFns.Push.Cuts
import ProverAsm.Heavy

/-!
# `leaf::push_terms`: its call of `add_term`, and its return

- `add_leaf`: a leaf that calls `add_term` on the term in the frame, to the cut after it or to a stop of `add_term`;
- `fin`: the return.
-/

namespace ProverAsm.Bus.X64.LeafFns.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage (inRange_base apart_of_disjoint)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks inRegions_nil inRegions_one vblk leafWord scratchRet_of_scratch)
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Coord addTerm)
open ProverAsm.Bus.X64.Balance.Steps (limbW limbW_lt usize_e)
open ProverAsm.Bus.X64.LeafFns.Add (addTermLabel AddTo el ofNat_toNat_lt)
open ProverX64V3Clmul.Bus.LeafPushTerms

set_option linter.unusedSectionVars false

@[expose] public section

/-- The header's words after a call: ghosts 30, 40, 33. -/
def resH : List (Nat × Nat × Nat) := [(1, 0, 30), (1, 8, 40), (1, 16, 33)]

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ : RtState} {m : MachineData} {gv r0 : List Blk}
  {r : Array Term × E} {tm : Term} {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState} {t : Nat}

theorem blk0 {t i ret : Nat} {rg : List (Reg64 × Sym)} {g : Nat → BitVec 64} : blks 7 (mk t i ret rg) g = [] := rfl

/-- The ghost of a word that the callee left. -/
theorem gC_at {σs : List (Nat × Sym)} {resM : List (Nat × Nat × Nat)} {env : Env} {d2 : MachineData} {r o j v : Nat} {b : BitVec 64}
    (hf : resM.find? (fun q ↦ q.2.2 == j) = some (r, o, j)) (hb : env.base r = b) (h : UsizeAt d2.dmem (off b o) v) :
    gC σs [] resM env d2 j = BitVec.ofNat 64 v := by
  unfold gC
  rw [List.find?_nil, hf]
  simp only
  rw [hb]
  exact ProverAsm.Bus.X64.word_of_usizeAt h

/-- The header in memory after a leaf that kept its words. -/
theorem hdr_terms {i ret : Nat} {rg : List (Reg64 × Sym)} {P : (Nat → BitVec 64) → DataMem → Prop} {bl : (Nat → BitVec 64) → List Blk}
    (hA : AtO (pm rt S σ m gv r0) k 7 [1, 2] (mk t i ret rg) bl P g st) (hm : Match ((mk t i ret rg).envAt k g st.data) Sy st1.data)
    (hel : el (mk t i ret rg) Sy 1 [.var 30, .var 40, .var 33] = true) (h : HdP r g st1.data.dmem) :
    TermsAt st1.data.dmem (reg m .rcx) (g 40) r.1 ∧ UsizeAt st1.data.dmem (reg m .rcx) (g 30).toNat := by
  have hb := (regs_at hA).1
  simp only [el, List.mapIdx_cons, List.mapIdx_nil, List.all_cons, List.all_nil, Bool.and_eq_true] at hel
  obtain ⟨w0, w1, w2, -⟩ := hel
  have u0 := leafWord (st := st) hm w0 hb
  have u1 := leafWord (st := st) hm w1 hb
  have u2 := leafWord (st := st) hm w2 hb
  have hle := h.le
  have hlt := h.lt
  rw [show (Sym.var 33).eval ((mk t i ret rg).envAt k g st.data) = g 33 from rfl, h.len, ofNat_toNat_lt (by omega)] at u2
  rw [show ∀ a : BitVec 64, off a (8 * 0) = a from BitVec.add_zero] at u0
  exact ⟨⟨⟨_, u0, u1, u2, h.le, h.lt, h.ne, h.al⟩, h.arr⟩, u0⟩

/-- A byte of the header or of the constant is the call's own, and off a callee's stack. -/
theorem wl_byte (C : (pm rt S σ m gv r0).Ok) {d : MachineData} (hsp : rspOf d = (pm rt S σ m gv r0).base) (hSc : Sc + 112 ≤ S) {b : Blk} (hb : b ∈ wlP m)
    {a : BitVec 64} (ha : InRange b.1 b.2 a) : (pm rt S σ m gv r0).Mine a ∧ ¬ scratchRet d Sc a :=
  ⟨.inr ⟨b, hb, ha⟩, fun h ↦ (C.wl a ⟨b, hb, ha⟩).2.2.1 (C.callee_stack hsp hSc h)⟩

/-- **The call of `add_term`.** -/
theorem add_leaf (C : (pm rt S σ m gv r0).Ok) (hadd : AddTo Stp rt Sc) (hSc : Sc + 112 ≤ S)
    (hA : AtO (pm rt S σ m gv r0) k 7 [1, 2] (arm t) blG (HdP r) g st) (hm : Match ((arm t).envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok ((arm t).envAt k g st.data) k st1 (.call addTermLabel 145))
    (hok : callOk2 [] [] resH (arm t) (done t) 7 Sy [(0, 0, 112)] [(1, 0, 24)] [] = true)
    (hck : callCk 112 7 [1, 2] (arm t) (done t) [] [] resH Sy [(0, 0, 112)] [(1, 0, 24)] = true)
    (hel : el (arm t) Sy 1 [.var 30, .var 40, .var 33] = true) (hrdi : Sy.reg .rdi = some (.ptr 1 0)) (hrsi : Sy.reg .rsi = some (.ptr 0 16))
    (htm : TermAt st1.data.dmem (off (pm rt S σ m gv r0).base 16) tm) (h51 : r.1.size < 2 ^ 51) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtO (pm rt S σ m gv r0) k 7 [1, 2] (done t) blG (HdP (addTerm r.1 tm, r.2)) g' st2) ∨ Stp st2) st1 := by
  have hb1 := (regs_at hA).1
  have b1 : ((arm t).envAt k g st.data).base 1 = reg m .rcx := Env.base_eq hb1
  have b0 : ((arm t).envAt k g st.data).base 0 = (pm rt S σ m gv r0).base :=
    (Env.base_eq (show ((arm t).regions g)[0]? = some (g 17, 120) from rfl)).trans (AtO.base0 hA)
  have edi : reg st1.data .rdi = reg m .rcx := (reg_ptr hm 0 hrdi b1).trans (BitVec.add_zero _)
  have esi : reg st1.data .rsi = off (pm rt S σ m gv r0).base 16 := reg_ptr hm 16 hrsi b0
  have hnw : NoWrap (reg m .rcx) 24 := hA.wf.noWrap 1 _ _ hb1
  have hnw' : (reg m .rcx).toNat + 24 ≤ 2 ^ 64 := hnw
  have objs : objAt st1.data [(.rdi, 24), (.rsi, 48)] = [(reg m .rcx, 24), (off (pm rt S σ m gv r0).base 16, 48)] := by
    unfold objAt
    rw [List.map_cons, List.map_cons, List.map_nil, edi, esi]
  have slot := fun (hsp : rspOf st1.data = (pm rt S σ m gv r0).base) ↦ C.slot_off hsp (Sc := Sc) hSc (o := 16) (n := 48) (by decide) (by decide : 16 + 48 ≤ 112) (by decide)
  refine (AtO.callC (B := done t) (Sc := Sc) (gv := blG g) (rest := []) (bl' := fun _ ↦ blG) (P' := fun _ ↦ HdP (addTerm r.1 tm, r.2)) C hA hm hpc
    (hadd r.1 tm (g 40) (g 30).toNat) hok hck hSc (by rw [List.append_nil]) (fun a h ↦ h) (fun hsp ↦ ?_) ?_ (fun a ha ↦ ?_) (fun σ1 H hsp ↦ ?_)
    fun σ1 came d2 H hq ↦ ?_).mono fun st2 h ↦ h.imp_left fun ⟨_, g', h⟩ ↦ ⟨g', h⟩
  · rw [objs]
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨Nat.succ_pos _, hnw, fun a ha ↦ (wl_byte C hsp hSc (.head _) ha).imp_left .inl⟩
    · exact ⟨Nat.succ_pos _, (slot hsp).1, fun a ha ↦ ((slot hsp).2 a ha).imp_left .inl⟩
  · rw [objs]
    obtain ⟨s1, s2, s3, s4⟩ := C.stack
    have s1 : S ≤ (rspOf m).toNat := s1
    have s2 : (rspOf m).toNat + 8 ≤ 2 ^ 64 := s2
    have s3 : 112 ≤ S := s3
    have s4 : (pm rt S σ m gv r0).base.toNat = (rspOf m).toNat - 112 := s4
    have e : (off (pm rt S σ m gv r0).base 16).toNat = (pm rt S σ m gv r0).base.toNat + 16 := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
    refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hb
    refine apart_of_disjoint hnw (by show (off (pm rt S σ m gv r0).base 16).toNat + 48 ≤ _; omega) (Nat.succ_pos _) (Nat.succ_pos _) fun a h1 h2 ↦ (C.wl a ⟨_, .head _, h1⟩).2.2.1 (scratchRet_of_scratch (C.frame_scratch ?_))
    have h2 : InRange (off (pm rt S σ m gv r0).base 16) 48 a := h2
    have h2 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp h2
    exact (NativeRustcX64.Sym.inRange_iff (by show _ + 112 ≤ _; omega)).mpr (by
      show (pm rt S σ m gv r0).base.toNat ≤ a.toNat ∧ a.toNat < (pm rt S σ m gv r0).base.toNat + 112
      omega)
  · have ha : InRange (reg m .rcx) 24 a := by rw [← edi]; exact inRegions_one.mp ha
    have ha := (NativeRustcX64.Sym.inRange_iff hnw').mp ha
    exact ⟨_, List.mem_singleton_self _, _, _, hb1, by simp only; omega, by simp only; omega⟩
  · obtain ⟨h1, h2⟩ := hdr_terms hA hm hel (H.box _ fun _ _ _ ↦ rfl)
    rw [edi, esi]
    exact ⟨h1, h2, htm, h51⟩
  · obtain ⟨tp', cap', rfl, ht, hu⟩ := hq
    rw [edi] at ht hu
    have hH : HdP r g st1.data.dmem := H.box _ fun _ _ _ ↦ rfl
    obtain ⟨v1, v2, v3, v4, u1, u2, ha⟩ := terms_arr ht hu
    have g30 : gC [] [] resH ((arm t).envAt k g st.data) d2 30 = BitVec.ofNat 64 cap' := gC_at (r := 1) (o := 0) rfl b1 (by rwa [off, BitVec.add_zero])
    have g40 : gC [] [] resH ((arm t).envAt k g st.data) d2 40 = tp' := (gC_at (r := 1) (o := 8) rfl b1 u1).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    have g33 : gC [] [] resH ((arm t).envAt k g st.data) d2 33 = BitVec.ofNat 64 (addTerm r.1 tm).size := gC_at (r := 1) (o := 16) rfl b1 u2
    have gk : ∀ l < 3, gC [] [] resH ((arm t).envAt k g st.data) d2 (53 + l) = g (53 + l) := fun l hl ↦ by interval_cases l <;> rfl
    have hc : (BitVec.ofNat 64 cap').toNat = cap' := ofNat_toNat_lt (by omega)
    have hbl : blG (gC [] [] resH ((arm t).envAt k g st.data) d2) = vblk tp' 48 cap' := by unfold blG; rw [g30, g40, hc]
    refine ⟨by rw [hbl, List.append_nil], fun _ d' hd' ↦ ⟨g33, by rw [g30, hc]; exact v1, by rw [g30, hc]; exact v2, by rw [g40]; exact v3, by rw [g40]; exact v4,
      fun l hl ↦ (gk l hl).trans (hH.k l hl), by rw [g40]; exact arr_keep v1 ha fun a hx ↦ hd' a (by rw [hbl]; exact hx) inRegions_nil⟩⟩

/-! ## The return -/

/-- The check of the return. -/
@[expose] def ckR (t : Nat) (Sy : SState) : Bool :=
  retCk 112 7 [1, 2] (done t) Sy [] && el (done t) Sy 1 [.var 30, .var 40, .var 33] && el (done t) Sy 2 [.var 53, .var 54, .var 55]

theorem fin_leaf (C : (pm rt S σ m gv r0).Ok) (hA : AtO (pm rt S σ m gv r0) k 7 [1, 2] (done t) blG (HdP r) g st)
    (hm : Match ((done t).envAt k g st.data) Sy st1.data) (hpc : st1.pc = Int64.ofBitVec ((Sym.var 16).eval ((done t).envAt k g st.data)))
    (hck : ckR t Sy = true) : Done Stp rt S σ m gv r st1 := by
  simp only [ckR, Bool.and_eq_true] at hck
  obtain ⟨⟨k1, k2⟩, k3⟩ := hck
  obtain ⟨a1, a2, σ2, E, H⟩ := AtO.ret C hA hm hpc k1
  have hH : HdP r g st1.data.dmem := H.box _ fun _ _ _ ↦ rfl
  obtain ⟨h1, h2⟩ := hdr_terms hA hm k2 hH
  refine .inl ⟨a1, a2, σ2, _, E, _, _, rfl, h1, h2, usize_e fun l hl ↦ ?_⟩
  have hb := (regs_at hA).2.1
  simp only [el, List.mapIdx_cons, List.mapIdx_nil, List.all_cons, List.all_nil, Bool.and_eq_true] at k3
  obtain ⟨w0, w1, w2, -⟩ := k3
  have e : UsizeAt st1.data.dmem (off (reg m .r8) (8 * l)) (g (53 + l)).toNat := by
    interval_cases l
    · exact leafWord (A := done t) (st := st) hm w0 hb
    · exact leafWord (A := done t) (st := st) hm w1 hb
    · exact leafWord (A := done t) (st := st) hm w2 hb
  rwa [hH.k l hl, ofNat_toNat_lt (limbW_lt _ _)] at e

theorem ckD : (ckR 0 wD0.S0 && ckR 1 wD1.S0 && ckR 2 wD2.S0 && ckR 3 wD3.S0 && ckR 4 wD4.S0 && ckR 5 wD5.S0 && ckR 6 wD6.S0) = true := by decide +kernel

/-- **The return.** -/
theorem fin (hp : Placed code k) (C : (pm rt S σ m gv r0).Ok) (ht : t < 7) (hA : AtO (pm rt S σ m gv r0) k 7 [1, 2] (done t) blG (HdP r) g st) :
    Eventually (step1 Host.exe) (Done Stp rt S σ m gv r) st := by
  have hk := ckD
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hk
  interval_cases t
  · exact At2.walk hp hA (cuts := []) (jt := J) wD0 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (fin_leaf C hA hm hpc k0), trivial⟩
  · exact At2.walk hp hA (cuts := []) (jt := J) wD1 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (fin_leaf C hA hm hpc k1), trivial⟩
  · exact At2.walk hp hA (cuts := []) (jt := J) wD2 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (fin_leaf C hA hm hpc k2), trivial⟩
  · exact At2.walk hp hA (cuts := []) (jt := J) wD3 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (fin_leaf C hA hm hpc k3), trivial⟩
  · exact At2.walk hp hA (cuts := []) (jt := J) wD4 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (fin_leaf C hA hm hpc k4), trivial⟩
  · exact At2.walk hp hA (cuts := []) (jt := J) wD5 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (fin_leaf C hA hm hpc k5), trivial⟩
  · exact At2.walk hp hA (cuts := []) (jt := J) wD6 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (fin_leaf C hA hm hpc k6), trivial⟩

end

#guard_axioms add_leaf
#guard_axioms fin

end ProverAsm.Bus.X64.LeafFns.Push
