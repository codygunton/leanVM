module

public import ProverAsm.Bus.X64.LeafFns.Push.Child
import all ProverAsm.Bus.X64.LeafFns.Push.Cuts
import ProverAsm.Heavy

/-!
# `leaf::push_terms`: the loop over a `Sum`'s children

`HeadP j`: at the head of the loop, the first `j` children done. `loop`: from there to the end of the function, by the contract of the calls on lower coordinates (`Rec`).
-/

namespace ProverAsm.Bus.X64.LeafFns.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage (inRange_base)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff SpecTo blks inRegions_nil inRegions_one vblk leafWord null_test)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq load_usize)
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Coord pushTerms)
open ProverAsm.Bus.X64.Balance.Steps (limbW limbW_lt e_usize usize_e)
open ProverAsm.Bus.X64.LeafFns.Add (el ofNat_toNat_lt)
open ProverX64V3Clmul.Bus.LeafPushTerms

set_option linter.unusedSectionVars false
set_option Elab.async false

@[expose] public section

/-- The header's words and the constant's after a call. -/
def resA : List (Nat × Nat × Nat) := [(1, 0, 30), (1, 8, 40), (1, 16, 33), (2, 0, 53), (2, 8, 54), (2, 16, 55)]

def σB : List (Nat × Sym) := [(20, .bin .shl .W64 (.load 4 24 8) (.lit 5)), (21, .load 4 16 8)]
def σC : List (Nat × Sym) := [(21, .bin .add .W64 (.var 21) (.lit 32))]
def dec : Sym := .bin .add .W64 (.lit 18446744073709551584) (.var 20)
def σN : List (Nat × Sym) := [(20, dec)]
def clA : List (Nat × Nat × Nat) := [(1, 0, 24), (2, 0, 24)]

theorem ck6 : (eg (arm 6) (done 6) [] w6.S0 [] && eg (arm 6) head σB w6.S1 [] && eg next head σN wN.S0 [] && eg next (done 6) [] wN.S0 []) = true := by decide +kernel
theorem okH : callOk2 σC [] resA head next 7 wH.S0 [(0, 0, 112)] clA [] = true := by decide +kernel
theorem ckH : callCk 112 7 [1, 2] head next σC [] resA wH.S0 [(0, 0, 112)] clA = true := by decide +kernel
theorem rgH : (wH.S0.reg .rdi = some (.var 21) ∧ wH.S0.reg .rsi = some (.ptr 3 0) ∧ wH.S0.reg .rdx = some (.var 3) ∧ wH.S0.reg .rcx = some (.ptr 1 0) ∧
    wH.S0.reg .r8 = some (.ptr 2 0)) ∧ el head wH.S0 1 [.var 30, .var 40, .var 33] = true ∧ el head wH.S0 2 [.var 53, .var 54, .var 55] = true := by decide +kernel

/-- What the call did, `r` the model's result. -/
def Did [Host] (rt : Runtime) (S : Nat) (σ : RtState) (gv : List Blk) (r : Array Term × E) (m m' : MachineData) : Prop :=
  ∃ σ2 came, Eff rt S σ σ2 (InRegions (wlP m)) gv came m m' ∧
    ∃ tp' cap', came = vblk tp' 48 cap' ∧ TermsAt m'.dmem (reg m .rcx) tp' r.1 ∧ UsizeAt m'.dmem (reg m .rcx) cap' ∧ BytesAt m'.dmem (reg m .r8) r.2.toBytes

/-- **The calls on coordinates lower than `n`.** -/
def Rec [Host] (Stp : MachineState → Prop) (rt : Runtime) (S n : Nat) : Prop :=
  ∀ (c : Coord), c.height < n → ∀ w pub ts kc tp cap inputs, PushTermsFit c ts → ∀ σ,
    SpecTo Stp (Kraken.label! pushTermsLabel) (PushTermsPre rt S σ c w pub ts kc tp cap inputs)
      (Did rt (S + 112 * c.height) σ (vblk tp 48 cap) (pushTerms pub w c (ts, kc)))

/-- **The loop's state**: `i` children passed, the first `j` of them in the result. -/
structure LoopP (pub : Nat) (w : E) (cs : List Coord) (st : Array Term × E) (p : BitVec 64) (j i : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  hd : HdP (acc pub w cs st i) g d
  left : g 20 = BitVec.ofNat 64 (32 * (cs.length - j))
  ptr : g 21 = off p (32 * i)

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sf k : Nat} {σ : RtState} {m : MachineData} {gv r0 : List Blk}
  {r : Array Term × E} {cs : List Coord} {w : E} {pub : Nat} {ts : Array Term} {kc : E} {tp p : BitVec 64} {cap j : Nat} {inputs : BitVec 64 → Prop}
  {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState} {t : Nat}

/-- The constant in memory after a leaf that kept its words. -/
theorem const_mem {i ret : Nat} {rg : List (Reg64 × Sym)} {P : (Nat → BitVec 64) → DataMem → Prop} {bl : (Nat → BitVec 64) → List Blk}
    (hA : AtO (pm rt S σ m gv r0) k 7 [1, 2] (mk t i ret rg) bl P g st) (hm : Match ((mk t i ret rg).envAt k g st.data) Sy st1.data)
    (hel : el (mk t i ret rg) Sy 2 [.var 53, .var 54, .var 55] = true) {d : DataMem} (h : HdP r g d) : BytesAt st1.data.dmem (reg m .r8) r.2.toBytes := by
  refine usize_e fun l hl ↦ ?_
  have hb := (regs_at hA).2.1
  simp only [el, List.mapIdx_cons, List.mapIdx_nil, List.all_cons, List.all_nil, Bool.and_eq_true] at hel
  obtain ⟨w0, w1, w2, -⟩ := hel
  have e : UsizeAt st1.data.dmem (off (reg m .r8) (8 * l)) (g (53 + l)).toNat := by
    interval_cases l
    · exact leafWord (A := mk t i ret rg) (st := st) hm w0 hb
    · exact leafWord (A := mk t i ret rg) (st := st) hm w1 hb
    · exact leafWord (A := mk t i ret rg) (st := st) hm w2 hb
  rwa [h.k l hl, ofNat_toNat_lt (limbW_lt _ _)] at e

/-- **The call on child `j`.** -/
theorem call_child (h : PushTermsPre rt S σ (.sum cs) w pub ts kc tp cap inputs m) (F : Fx (pm rt Sf σ m gv r0) inputs) (hrec : Rec Stp rt S (Coord.sum cs).height)
    (hSf : S + 112 * (Coord.sum cs).height ≤ Sf) (hfit : PushTermsFit (.sum cs) ts) (hj : j < cs.length)
    (hp : UsizeAt m.dmem (off (reg m .rdi) 16) p.toNat) (hnw : NoWrap p (32 * cs.length)) (hpl : Placed code k)
    (hA : AtO (pm rt Sf σ m gv r0) k 7 [1, 2] head blG (LoopP pub w cs (ts, kc) p j j) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtO (pm rt Sf σ m gv r0) k 7 [1, 2] next blG (LoopP pub w cs (ts, kc) p j (j + 1)) g' st2) ∨ Stp st2) st := by
  have C := F.ok
  have hlt := height_lt (List.getElem_mem hj)
  have hSc : S + 112 * cs[j].height + 112 ≤ Sf := by omega
  have hfj : PushTermsFit cs[j] (acc pub w cs (ts, kc) j).1 := (acc_size hj).trans hfit
  refine At2.walk hpl hA (cuts := cuts) (jt := J) wH ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, k6, k7⟩ := rgH
  obtain ⟨hb1, hb2, hb3, -⟩ := regs_at hA
  have b1 : (head.envAt k g st.data).base 1 = reg m .rcx := Env.base_eq hb1
  have b2 : (head.envAt k g st.data).base 2 = reg m .r8 := Env.base_eq hb2
  have b3 : (head.envAt k g st.data).base 3 = reg m .rsi := Env.base_eq hb3
  have hz : ∀ a : BitVec 64, off a 0 = a := BitVec.add_zero
  have rcx : reg st1.data .rcx = reg m .rcx := (reg_ptr hm 0 k4 b1).trans (hz _)
  have r8 : reg st1.data .r8 = reg m .r8 := (reg_ptr hm 0 k5 b2).trans (hz _)
  have rsi : reg st1.data .rsi = reg m .rsi := (reg_ptr hm 0 k2 b3).trans (hz _)
  have rdi : reg st1.data .rdi = g 21 := hm.regs .rdi _ k1
  have rdx : reg st1.data .rdx = reg m .rdx := (hm.regs .rdx _ k3).trans (hA.fixed.regs .rdx)
  refine AtO.call (B := next) (Sc := S + 112 * cs[j].height) (rest := []) (bl' := blG) (P' := LoopP pub w cs (ts, kc) p j (j + 1))
    (σs := σC) (res := []) (resM := resA) (lim := [(0, 0, 112)]) (clim := clA) C hA hm hpc
    (hrec cs[j] hlt w pub (acc pub w cs (ts, kc) j).1 (acc pub w cs (ts, kc) j).2 (g 40) (g 30).toNat (fun a ↦ inputs a ∧ (m.dmem.get? a).isSome) hfj) okH ckH hSc
    (fun a h ↦ h) (fun σ1 H _ hsp ↦ ?_) fun σ1 d2 H hsp ⟨σ2, came, E, tp', cap', hcm, ht, hc, hk⟩ ↦ ?_
  · have hH := H.box _ fun _ _ _ ↦ rfl
    obtain ⟨t1, t2⟩ := hdr_terms hA hm k6 hH.hd
    exact child_pre h F hj H hsp hSc hp hnw (rdi.trans hH.ptr) rsi rdx rcx r8 t1 t2 (const_mem hA hm k7 hH.hd)
  · have hH := H.box _ fun _ _ _ ↦ rfl
    rw [rcx] at ht hc
    rw [r8] at hk
    have hr : pushTerms pub w cs[j] ((acc pub w cs (ts, kc) j).1, (acc pub w cs (ts, kc) j).2) = acc pub w cs (ts, kc) (j + 1) := (foldl_take_succ pub w cs (ts, kc) hj).symm
    rw [hr] at ht hk
    obtain ⟨v1, v2, v3, v4, u1, u2, ha⟩ := terms_arr ht hc
    have g30 : gC σC [] resA (head.envAt k g st.data) d2 30 = BitVec.ofNat 64 cap' := gC_at (r := 1) (o := 0) rfl b1 (by rw [hz]; exact hc)
    have g40 : gC σC [] resA (head.envAt k g st.data) d2 40 = tp' := (gC_at (r := 1) (o := 8) rfl b1 u1).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    have g33 : gC σC [] resA (head.envAt k g st.data) d2 33 = BitVec.ofNat 64 (acc pub w cs (ts, kc) (j + 1)).1.size := gC_at (r := 1) (o := 16) rfl b1 u2
    have gk : ∀ l < 3, gC σC [] resA (head.envAt k g st.data) d2 (53 + l) = BitVec.ofNat 64 (limbW (acc pub w cs (ts, kc) (j + 1)).2 l) := fun l hl ↦ by
      interval_cases l
      · exact gC_at (r := 2) (o := 0) rfl b2 (e_usize hk (k := 0) (by decide))
      · exact gC_at (r := 2) (o := 8) rfl b2 (e_usize hk (k := 1) (by decide))
      · exact gC_at (r := 2) (o := 16) rfl b2 (e_usize hk (k := 2) (by decide))
    have g20 : gC σC [] resA (head.envAt k g st.data) d2 20 = g 20 := rfl
    have g21 : gC σC [] resA (head.envAt k g st.data) d2 21 = off p (32 * (j + 1)) := by
      show BinOp.apply .add .W64 (g 21) (BitVec.ofNat 64 32) = _
      rw [add_eq, hH.ptr, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    have hct : (BitVec.ofNat 64 cap').toNat = cap' := ofNat_toNat_lt (by omega)
    have hbl : blG (gC σC [] resA (head.envAt k g st.data) d2) = vblk tp' 48 cap' := by unfold blG; rw [g30, g40, hct]
    refine ⟨σ2, _, _, ⟨E.frame.mono (fun a hx ↦ hx.imp_right fun hx ↦ ?_) fun _ h ↦ h, E.saved, E.df, E.hole, E.live, E.new⟩, by rw [List.append_nil]; exact .rfl,
      by rw [hbl, List.append_nil, hcm], fun _ d' hd' ↦ ⟨⟨g33, by rw [g30, hct]; exact v1, by rw [g30, hct]; exact v2, by rw [g40]; exact v3, by rw [g40]; exact v4,
        gk, by rw [g40]; exact arr_keep v1 ha fun a hx ↦ hd' a (by rw [hbl]; exact hx) inRegions_nil⟩, g20.trans hH.left, g21⟩⟩
    obtain ⟨b, hb, ha⟩ := hx
    simp only [wlP, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · rw [rcx] at ha
      have hn : (reg m .rcx).toNat + 24 ≤ 2 ^ 64 := hA.wf.noWrap 1 _ _ hb1
      have ha := (NativeRustcX64.Sym.inRange_iff hn).mp ha
      exact ⟨(1, 0, 24), .head _, _, _, hb1, by simp only; omega, by simp only; omega⟩
    · rw [r8] at ha
      have hn : (reg m .r8).toNat + 24 ≤ 2 ^ 64 := hA.wf.noWrap 2 _ _ hb2
      have ha := (NativeRustcX64.Sym.inRange_iff hn).mp ha
      exact ⟨(2, 0, 24), .tail _ (.head _), _, _, hb2, by simp only; omega, by simp only; omega⟩

/-- The ghosts that an edge keeps. -/
theorem gOf_keep {σs : List (Nat × Sym)} {A : Cut2} {d : MachineData} {l : List Nat} (h : l.all (fun j ↦ (σs.lookup j).isNone) = true) :
    ∀ j ∈ l, gOf σs (A.envAt k g d) j = g j := fun j hj ↦ by
  have := List.all_eq_true.mp h j hj
  unfold gOf sv
  rw [Option.isNone_iff_eq_none.mp this]
  rfl

/-- An edge with no write, the buffer where it was. -/
theorem quiet {A B : Cut2} {σs : List (Nat × Sym)} {P P' : (Nat → BitVec 64) → DataMem → Prop} (C : (pm rt S σ m gv r0).Ok)
    (hA : AtO (pm rt S σ m gv r0) k 7 [1, 2] A blG P g st) (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hck : eg A B σs Sy [] = true) (hbA : blks 7 A g = []) (hbB : blks 7 B (gOf σs (A.envAt k g st.data)) = [])
    (hg : ∀ j ∈ [30, 40], gOf σs (A.envAt k g st.data) j = g j) (hP : ∀ d, P g d → P' (gOf σs (A.envAt k g st.data)) d) :
    ∃ g', AtO (pm rt S σ m gv r0) k 7 [1, 2] B blG P' g' st1 := by
  simp only [eg, Bool.and_eq_true] at hck
  have hb : blG (gOf σs (A.envAt k g st.data)) = blG g := by unfold blG; rw [hg 30 (by decide), hg 40 (by decide)]
  refine ⟨_, AtO.edge (bl' := blG) (P' := P') C hA hm hpc hck.1 hck.2 fun σ' H ↦ ?_⟩
  rw [hbB, hb]
  rw [hbA] at H
  exact H.move .rfl opIn_nil fun d hd ↦ hP d (H.box d hd)

theorem HdP.congr {g' : Nat → BitVec 64} {d : DataMem} (h : HdP r g d) (hg : ∀ j ∈ [30, 40, 33, 53, 54, 55], g' j = g j) : HdP r g' d := by
  have e := fun j hj ↦ hg j hj
  refine ⟨(e 33 (by decide)).trans h.len, by rw [e 30 (by decide)]; exact h.le, by rw [e 30 (by decide)]; exact h.lt, by rw [e 40 (by decide)]; exact h.ne,
    by rw [e 40 (by decide)]; exact h.al, fun l hl ↦ ?_, by rw [e 40 (by decide)]; exact h.arr⟩
  rw [e (53 + l) (by interval_cases l <;> decide)]
  exact h.k l hl

/-- **The loop**, from child `j`. -/
theorem loop (h : PushTermsPre rt S σ (.sum cs) w pub ts kc tp cap inputs m) (F : Fx (pm rt Sf σ m gv r0) inputs) (hrec : Rec Stp rt S (Coord.sum cs).height)
    (hSf : S + 112 * (Coord.sum cs).height ≤ Sf) (hfit : PushTermsFit (.sum cs) ts)
    (hp : UsizeAt m.dmem (off (reg m .rdi) 16) p.toNat) (hnw : NoWrap p (32 * cs.length)) (hpl : Placed code k) :
    ∀ (n j : Nat) (g : Nat → BitVec 64) (st : MachineState), cs.length - j = n → j < cs.length →
      AtO (pm rt Sf σ m gv r0) k 7 [1, 2] head blG (LoopP pub w cs (ts, kc) p j j) g st →
      Eventually (step1 Host.exe) (Done Stp rt Sf σ m gv (pushTerms pub w (.sum cs) (ts, kc))) st
  | 0, j, _, _, e, hj, _ => absurd hj (by omega)
  | n + 1, j, g, st, e, hj, hA => by
    refine Eventually.bind (call_child h F hrec hSf hfit hj hp hnw hpl hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨g1, hB⟩ | h1
    swap
    · exact .done _ (.inr h1)
    have hn : p.toNat + 32 * cs.length ≤ 2 ^ 64 := hnw
    have hk := ck6
    simp only [Bool.and_eq_true] at hk
    obtain ⟨⟨-, k3⟩, k4⟩ := hk
    have hL : LoopP pub w cs (ts, kc) p j (j + 1) g1 st1.data.dmem := by
      obtain ⟨-, σ1, H⟩ := hB.p
      exact H.box _ fun _ _ _ ↦ rfl
    have hd : dec.eval (next.envAt k g1 st1.data) = BitVec.ofNat 64 (32 * (cs.length - (j + 1))) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (g1 20) = _
      rw [add_eq, hL.left]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hz : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 dec (.lit 0))).eval (next.envAt k g1 st1.data) = b → (j + 1 = cs.length ↔ b = false) := fun {b} h ↦ by
      have h3 := cmp_iff (neg_eval h)
      rw [hd, show (Sym.lit 0).eval (next.envAt k g1 st1.data) = BitVec.ofNat 64 0 from rfl] at h3
      rw [show (b = false) ↔ (!b) = true by cases b <;> simp, ← h3]
      constructor
      · intro e; rw [← e]; simp
      · intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega
    refine At2.walk hpl hB (cuts := cuts) (jt := J) wN ⟨trivial, trivial, trivial⟩ ⟨fun st2 ⟨hm, hc, hpc⟩ ↦ ?_, fun st2 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
    · have hne : j + 1 ≠ cs.length := fun e ↦ nomatch (hz hc.1).mp e
      obtain ⟨g2, hD⟩ := quiet (A := next) (B := head) (P' := LoopP pub w cs (ts, kc) p (j + 1) (j + 1)) F.ok hB hm hpc k3 rfl rfl (gOf_keep (by decide)) fun d hx ↦
        ⟨hx.hd.congr (gOf_keep (by decide)), hd, hx.ptr⟩
      exact loop h F hrec hSf hfit hp hnw hpl n (j + 1) g2 st2 (by omega) (by omega) hD
    · have he : j + 1 = cs.length := (hz hc.1).mpr rfl
      obtain ⟨g2, hD⟩ := quiet (A := next) (B := done 6) (P' := HdP (acc pub w cs (ts, kc) (j + 1))) F.ok hB hm hpc k4 rfl rfl (gOf_keep (by decide)) fun d hx ↦ hx.hd.congr (gOf_keep (by decide))
      have := fin (Stp := Stp) hpl F.ok (by decide) hD
      rwa [he, show acc pub w cs (ts, kc) cs.length = pushTerms pub w (.sum cs) (ts, kc) by rw [pushTerms_sum]; unfold acc; rw [List.take_length]] at this

/-- **`Sum`'s arm.** -/
theorem sum_arm (h : PushTermsPre rt S σ (.sum cs) w pub ts kc tp cap inputs m) (F : Fx (pm rt Sf σ m gv r0) inputs) (hrec : Rec Stp rt S (Coord.sum cs).height)
    (hSf : S + 112 * (Coord.sum cs).height ≤ Sf) (hfit : PushTermsFit (.sum cs) ts) (hpl : Placed code k)
    (hA : AtO (pm rt Sf σ m gv r0) k 7 [1, 2] (arm 6) blG (HdP (ts, kc)) g st) :
    Eventually (step1 Host.exe) (Done Stp rt Sf σ m gv (pushTerms pub w (.sum cs) (ts, kc))) st := by
  have hin := h.2.2.2.2.1
  obtain ⟨-, p, ⟨cp, v0, v1, v2, -⟩, hnw, -⟩ := h.2.2.1
  rw [off_off] at v1 v2
  have hn : p.toNat + 32 * cs.length ≤ 2 ^ 64 := hnw
  have hk := ck6
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨k1, k2⟩, -⟩, -⟩ := hk
  have keep : ∀ {o v}, o + 8 ≤ 32 → UsizeAt m.dmem (off (reg m .rdi) o) v → UsizeAt st.data.dmem (off (reg m .rdi) o) v := fun {o v} ho hu ↦ by
    obtain ⟨-, σ1, H⟩ := hA.p
    refine ⟨hu.1, fun i hi ↦ ?_⟩
    have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
    refine (same H (F.c _ (inputs_of_needed hin fun d hd ↦ ?_) ?_)).trans (hu.2 i hi)
    · rw [off, addr_add]
      exact TCoordAt.mapped hd (o + i) (by simp only [csize]; omega)
    · rw [off, addr_add]
      exact TCoordAt.mapped h.2.2.1 (o + i) (by simp only [csize]; omega)
  have b4 : ((arm 6).envAt k g st.data).base 4 = reg m .rdi := Env.base_eq (regs_at hA).2.2.2
  have l24 : (Sym.load 4 24 8).eval ((arm 6).envAt k g st.data) = BitVec.ofNat 64 cs.length := load_usize (by rw [b4]; exact keep (by decide) v2)
  have l16 : (Sym.load 4 16 8).eval ((arm 6).envAt k g st.data) = p := (load_usize (by rw [b4]; exact keep (by decide) v1)).trans (by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hz : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 4 24 8) (.load 4 24 8)) (.lit 0)).eval ((arm 6).envAt k g st.data) = b →
      (cs.length = 0 ↔ b = true) := fun {b} h ↦ by
    rw [← null_test _ h, l24]
    constructor
    · intro e; rw [e]; rfl
    · intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat] at this
      have h0 : (0 : BitVec 64).toNat = 0 := rfl
      omega
  refine At2.walk hpl hA (cuts := cuts) (jt := J) w6 ⟨trivial, trivial, trivial⟩ ⟨fun st2 ⟨hm, hc, hpc⟩ ↦ ?_, fun st2 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have he : cs = [] := List.length_eq_zero_iff.mp ((hz hc.1).mpr rfl)
    obtain ⟨g2, hD⟩ := quiet (A := arm 6) (B := done 6) (P' := HdP (ts, kc)) F.ok hA hm hpc k1 rfl rfl (gOf_keep (by decide)) fun d hx ↦ hx.congr (gOf_keep (by decide))
    subst he
    exact fin hpl F.ok (by decide) hD
  · have he : cs.length ≠ 0 := fun e ↦ nomatch (hz hc.1).mp e
    obtain ⟨g2, hD⟩ := quiet (A := arm 6) (B := head) (P' := LoopP pub w cs (ts, kc) p 0 0) F.ok hA hm hpc k2 rfl rfl (gOf_keep (by decide)) fun d hx ↦
      ⟨hx.congr (gOf_keep (by decide)), by
        show BinOp.apply .shl .W64 ((Sym.load 4 24 8).eval _) (BitVec.ofNat 64 5) = _
        rw [l24, Mul.shl64 _ (by decide), Nat.sub_zero]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        omega, by
        show (Sym.load 4 16 8).eval _ = _
        rw [l16]
        exact (BitVec.add_zero _).symm⟩
    exact loop h F hrec hSf hfit v1 hnw hpl _ 0 g2 st2 rfl (by omega) hD

end

#guard_axioms sum_arm

end ProverAsm.Bus.X64.LeafFns.Push
