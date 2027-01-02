module

public import ProverAsm.Bus.X64.LeafFns.AddScan
import all ProverAsm.Bus.X64.LeafFns.AddCuts
public import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# `leaf::add_term` meets its contract

- `fin`: a return, from the header's three words and the terms in the buffer;
- `found_step`: the element found: its coefficient summed, or the element dropped;
- `room_step`: the append with room; `end_step`: the append, the buffer grown when it is full;
- `addTo`: the contract `AddTo`, from `grow_one`'s. It stops only where `grow_one` stops.
-/

namespace ProverAsm.Bus.X64.LeafFns.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.RawVec
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff SpecTo Al8 blks inRegions_nil inRegions_one vblk leafWord)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq sub_eq)
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt)
open ProverAsm.Contract.Prove.EntryImage (inRange_base)
open ProverAsm.Model.Bus.Leaves (Term Source addTerm swapRemove)
open ProverAsm.Bus.X64.Balance.Steps (Moved SrcW tagOf limbW limbW_lt limbW_add eq_zero_iff term_loads term_move term_coef
  term_of_words usize_e ofNat_inj xor_ofNat nbytes3_eval addTerm_push addTerm_found swapRemove_get swapRemove_size
  getElem_eq_getD)
open ProverX64V3Clmul.Bus.LeafAddTerm

set_option linter.unusedSectionVars false

@[expose] public section

/-- `RawVec<(Source, F192)>::grow_one`. -/
def termGrowSym : Label := "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecTNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf6SourceNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EE8grow_oneBR_"

/-- **`grow_one`'s contract** for a list whose new layout is valid, its stops in `Stp`. -/
def GrowTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, 48 * max (2 * h.cap.toNat) 4 + 8 ≤ 2 ^ 63 →
    SpecTo Stp (Kraken.label! termGrowSym) (GrowOnePreFor 48 rt S σ h) (GrowOnePostFor 48 8 rt S σ h)

/-- Where the function ends. -/
def Done [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) (gv : List Blk)
    (ts : Array Term) (t : Term) (st1 : MachineState) : Prop :=
  (st1.pc = retOf m ∧ rspOf st1.data = rspOf m + 8#64 ∧ ∃ σ2 came,
    Eff rt S σ σ2 (InRegions [(reg m .rdi, 24)]) gv came m st1.data ∧ ∃ tp' cap', came = vblk tp' 48 cap' ∧
      TermsAt st1.data.dmem (reg m .rdi) tp' (addTerm ts t) ∧ UsizeAt st1.data.dmem (reg m .rdi) cap') ∨ Stp st1

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ : RtState} {m : MachineData} {gv r0 : List Blk}
  {ts : Array Term} {t : Term} {tp : BitVec 64} {cap i : Nat} {g : Nat → BitVec 64} {st st1 : MachineState}

theorem ofNat_toNat_lt {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- **A return**, the header's words known and the terms in the buffer. -/
theorem fin {A : Cut2} {Sy : SState} {lim : List (Nat × Nat × Nat)} {P : (Nat → BitVec 64) → DataMem → Prop} {v : Sym}
    (C : (pm rt S σ m gv r0).Ok) (hA : AtO (pm rt S σ m gv r0) k 3 [1] A (fun _ ↦ vblk tp 48 cap) P g st)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    (hck : retCk 32 3 [1] A Sy lim = true) (hel : el A Sy 1 [.var 30, .var 40, v] = true)
    (h1 : (A.regions g)[1]? = some (g 5, 24)) (h30 : g 30 = BitVec.ofNat 64 cap) (h40 : g 40 = tp)
    (hv : v.eval (A.envAt k g st.data) = BitVec.ofNat 64 (addTerm ts t).size) (R : Room (addTerm ts t).size tp cap)
    (hr : P g st1.data.dmem → Arr st1.data.dmem tp (addTerm ts t)) : Done Stp rt S σ m gv ts t st1 := by
  obtain ⟨a1, a2, σ2, E, H⟩ := AtO.ret C hA hm hpc hck
  have h5 : g 5 = reg m .rdi := hA.fixed.regs .rdi
  rw [h5] at h1
  simp only [el, List.mapIdx_cons, List.mapIdx_nil, List.all_cons, List.all_nil, Bool.and_eq_true] at hel
  obtain ⟨w0, w1, w2, -⟩ := hel
  have u0 := leafWord (st := st) hm w0 h1
  have u1 := leafWord (st := st) hm w1 h1
  have u2 := leafWord (st := st) hm w2 h1
  rw [hv, ofNat_toNat_lt (by have := R.le; have := R.lt; omega)] at u2
  rw [show (Sym.var 30).eval (A.envAt k g st.data) = g 30 from rfl, h30, ofNat_toNat_lt (by have := R.lt; omega),
    show ∀ a : BitVec 64, off a (8 * 0) = a from BitVec.add_zero] at u0
  rw [show (Sym.var 40).eval (A.envAt k g st.data) = g 40 from rfl, h40] at u1
  exact .inl ⟨a1, a2, σ2, _, E, tp, cap, rfl, ⟨⟨cap, u0, u1, u2, R.le, R.lt, R.ne, R.al⟩, hr (H.box _ fun _ _ _ ↦ rfl)⟩, u0⟩

/-- An element's place, as the code computes it. -/
theorem place_eval {env : Env} {x : Sym} {e : Nat} (hx : x.eval env = BitVec.ofNat 64 e) (h40 : env.vars 40 = tp)
    (he : 48 * e < 2 ^ 64) : (Sym.bin .add .W64 (.var 40) (ofs x)).eval env = off tp (48 * e) := by
  show BinOp.apply .add .W64 (env.vars 40) ((ofs x).eval env) = _
  rw [show (ofs x).eval env = BitVec.ofNat 64 (48 * e) from nbytes3_eval hx he, add_eq, h40, off]

theorem alE_ok {env : Env} {x : Sym} {e r : Nat} (hx : x.eval env = BitVec.ofNat 64 e) (h40 : env.vars 40 = tp)
    (he : 48 * e < 2 ^ 64) (hb : env.base r = off tp (48 * e)) :
    ∀ q ∈ alE x r, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have h1 := place_eval hx h40 he
  have h0 : env.base r + BitVec.ofInt 64 0 = env.base r := BitVec.add_zero _
  simp only [alE, List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl)
  · exact h1.trans (by rw [h0, hb])
  · refine Eq.trans ?_ (h1.trans (by rw [h0, hb]))
    show BinOp.apply .add .W64 _ _ = BinOp.apply .add .W64 _ _
    rw [add_eq, add_eq, BitVec.add_comm]

/-- The bytes `o` to `o + n` of an open element that a leaf did not write. -/
theorem kept_bytes {A : Cut2} {Sy : SState} {lim : List (Nat × Nat × Nat)} (hwf : (A.envAt k g st.data).WFRo)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hw : writesWithin Sy lim = true) {a : BitVec 64}
    (h : ¬ InLim (A.envAt k g st.data) lim a) : st1.data.dmem.get? a = st.data.dmem.get? a :=
  hm.sameOutside_within hwf hw a h

/-- **Two arrays' terms agree** but at `i`. -/
theorem arr_set {d : DataMem} {u : Term} (hx : ArrX d tp ts i) (hu : TermAt d (off tp (48 * i)) u) :
    Arr d tp (ts.setIfInBounds i u) := fun j hj ↦ by
  have hj' : j < ts.size := by simpa using hj
  by_cases e : i = j
  · subst e
    rw [Array.getElem_setIfInBounds_self]
    exact hu
  · rw [Array.getElem_setIfInBounds_ne hj' e]
    exact hx j hj' (Ne.symm e)

/-- **The element dropped**: the last one is in its place. -/
theorem arr_drop {d : DataMem} {u : Term} (hi : i < ts.size)
    (hx : ∀ j (h : j < ts.size), j ≠ i → j + 1 < ts.size → TermAt d (off tp (48 * j)) ts[j])
    (hl : i + 1 < ts.size → TermAt d (off tp (48 * i)) (ts.getD (ts.size - 1) default)) :
    Arr d tp (swapRemove (ts.setIfInBounds i u) i) := fun j hj ↦ by
  have hs : (ts.setIfInBounds i u).size = ts.size := by simp
  have hj' : j + 1 < ts.size := by rw [swapRemove_size, hs] at hj; omega
  rw [getElem_eq_getD hj default, swapRemove_get (by rw [hs]; exact hi) (by rw [hs]; exact hj'), hs]
  have hg : ∀ n < ts.size, n ≠ i → (ts.setIfInBounds i u).getD n default = ts.getD n default := fun n hn hne ↦ by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Ne.symm hne)]
  split
  · rename_i e
    subst e
    rw [hg _ (by omega) (by omega)]
    exact hl hj'
  · rename_i e
    rw [hg _ (by omega) e, ← getElem_eq_getD (by omega)]
    exact hx j (by omega) e hj'

/-- The last element's index. -/
theorem pred_eval {env : Env} {n : Nat} (h : env.vars 33 = BitVec.ofNat 64 n) (h0 : 0 < n) (hn : n < 2 ^ 64) :
    pred.eval env = BitVec.ofNat 64 (n - 1) := by
  show BinOp.apply .sub .W64 (env.vars 33) (BitVec.ofNat 64 1) = _
  rw [sub_eq, h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- At the drop of element `i`. -/
def DropP (ts : Array Term) (t : Term) (tp : BitVec 64) (cap i : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Ld ts.size t tp cap g ∧ g 44 = BitVec.ofNat 64 i ∧ ArrX d tp ts i

/-- **The last element dropped.** -/
theorem drop_last (hp : Placed code k) (C : (pm rt S σ m gv r0).Ok) (R : Room ts.size tp cap) (hi : i + 1 = ts.size)
    {u : Term} (hadd : addTerm ts t = swapRemove (ts.setIfInBounds i u) i)
    (hA : AtO (pm rt S σ m gv r0) k 3 [1] c98 (fun _ ↦ vblk tp 48 cap) (DropP ts t tp cap i) g st) :
    Eventually (step1 Host.exe) (Done Stp rt S σ m gv ts t) st := by
  obtain ⟨-, σ1, H⟩ := hA.p
  obtain ⟨hL, h44, hx⟩ := H.box _ fun _ _ _ ↦ rfl
  have hsz : (addTerm ts t).size = ts.size - 1 := by rw [hadd, swapRemove_size]; simp
  have hle := R.le
  have htop := R.top
  have R' : Room (addTerm ts t).size tp cap := ⟨by omega, R.lt, R.ne, R.al, R.top⟩
  have hck := ck98
  simp only [eg, Bool.and_eq_true] at hck
  obtain ⟨⟨⟨-, k6, k7⟩, k8⟩, k9⟩ := hck
  have p42 : gOf σ1e (c98.envAt k g st.data) 42 = off tp (48 * i) :=
    place_eval (x := .var 44) (env := c98.envAt k g st.data) h44 hL.buf (by omega)
  have hB := AtO.edge (B := l98) (σs := σ1e) (bl' := fun _ ↦ vblk tp 48 cap)
    (P' := fun _ d ↦ ArrX d tp ts i) C hA hA.m hA.pc k6 k7 fun σ' H' ↦ by
      rw [show blks 3 l98 (gOf σ1e (c98.envAt k g st.data)) = [(off tp (48 * i), 48)] from congrArg (fun a ↦ [(a, 48)]) p42]
      exact H'.move .rfl (R.opIn1 (by omega)) fun d hd ↦ hx.move R (by omega) fun a ha hn ↦
        hd a ha fun h ↦ hn (inRegions_one.mp h)
  have gn : ∀ j ∈ [30, 40, 33, 44, 5], gOf σ1e (c98.envAt k g st.data) j = g j := fun j hj ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> rfl
  generalize gOf σ1e (c98.envAt k g st.data) = g1 at hB p42 gn
  have hb3 : (l98.envAt k g1 st.data).base 3 = off tp (48 * i) :=
    Env.base_eq (show (l98.regions g1)[3]? = some (off tp (48 * i), 48) from congrArg (fun a ↦ some (a, 48)) p42)
  have e40 : g1 40 = tp := (gn 40 (by decide)).trans hL.buf
  have e33 : g1 33 = BitVec.ofNat 64 ts.size := (gn 33 (by decide)).trans hL.len
  have e44 : g1 44 = BitVec.ofNat 64 i := (gn 44 (by decide)).trans h44
  have hpr : pred.eval (l98.envAt k g1 st.data) = BitVec.ofNat 64 (ts.size - 1) := pred_eval e33 (by omega) (by omega)
  have hb3' : (l98.envAt k g1 st.data).base 3 = off tp (48 * (ts.size - 1)) := hb3.trans (by congr 2; omega)
  have hB2 := AtO.ali hB (alE (.var 44) 3 ++ alE pred 3) fun q hq ↦ (List.mem_append.mp hq).elim
    (alE_ok (env := l98.envAt k g1 st.data) (x := .var 44) (e := i) e44 e40 (by omega) hb3 q)
    (alE_ok (env := l98.envAt k g1 st.data) (x := pred) hpr e40 (by omega) hb3' q)
  refine At2.walk hp hB2 (cuts := []) (jt := J) v98 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  exact fin C hB2 hm hpc k8 k9 rfl ((gn 30 (by decide)).trans hL.cap) e40
    ((pred_eval e33 (by omega) (by omega)).trans (by rw [hsz])) R' fun h ↦
      hadd ▸ arr_drop (by omega) (fun j hj hne _ ↦ h j hj hne) fun h2 ↦ by omega

/-- The bytes of an element that a leaf copied. -/
theorem copied {A : Cut2} {Sy : SState} {a b : BitVec 64} (hwf : (A.envAt k g st.data).WFRo)
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (r3 : (A.regions g)[3]? = some (a, 48)) (r4 : (A.regions g)[4]? = some (b, 48)) (hw : wr Sy 3 (ld 4) = true) :
    Moved st.data.dmem b st1.data.dmem a 48 := fun o ho ↦ by
  have b4 : (A.envAt k g st.data).base 4 = b := Env.base_eq r4
  have hj : o / 8 < 6 := by omega
  have h1 : UsizeAt st1.data.dmem (off a (8 * (o / 8))) ((Sym.load 4 (8 * (o / 8)) 8).eval (A.envAt k g st.data)).toNat :=
    wrote hm r3 hw (by unfold ld; exact List.mem_map.mpr ⟨o / 8, List.mem_range.mpr hj, rfl⟩) (by omega)
  have h2 := usizeAt_load (env := A.envAt k g st.data) (r := 4) (o := 8 * (o / 8)) fun i hi ↦ by
    rw [b4, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hwf.mapped 4 _ 48 r4 _ (by omega)
  rw [b4] at h2
  have e1 := ProverAsm.Bus.X64.bytes_of_usizeAt h1 (o % 8) (by omega)
  have e2 := ProverAsm.Bus.X64.bytes_of_usizeAt h2 (o % 8) (by omega)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at e1 e2
  exact e1.trans e2.symm

/-- **An element dropped that is not the last**: the last one goes to its place. -/
theorem drop_move (hp : Placed code k) (C : (pm rt S σ m gv r0).Ok) (R : Room ts.size tp cap) (hi : i + 1 < ts.size)
    {u : Term} (hadd : addTerm ts t = swapRemove (ts.setIfInBounds i u) i)
    (hA : AtO (pm rt S σ m gv r0) k 3 [1] c98 (fun _ ↦ vblk tp 48 cap) (DropP ts t tp cap i) g st) :
    Eventually (step1 Host.exe) (Done Stp rt S σ m gv ts t) st := by
  obtain ⟨-, σ1, H⟩ := hA.p
  obtain ⟨hL, h44, hx⟩ := H.box _ fun _ _ _ ↦ rfl
  have hsz : (addTerm ts t).size = ts.size - 1 := by rw [hadd, swapRemove_size]; simp
  have hle := R.le
  have htop := R.top
  have R' : Room (addTerm ts t).size tp cap := ⟨by omega, R.lt, R.ne, R.al, R.top⟩
  have hck := ck98
  simp only [eg, Bool.and_eq_true] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, -⟩, -⟩, -⟩ := hck
  have p42 : gOf σ2e (c98.envAt k g st.data) 42 = off tp (48 * i) :=
    place_eval (x := .var 44) (env := c98.envAt k g st.data) h44 hL.buf (by omega)
  have p47 : gOf σ2e (c98.envAt k g st.data) 47 = off tp (48 * (ts.size - 1)) :=
    place_eval (x := pred) (env := c98.envAt k g st.data) (pred_eval hL.len (by omega) (by omega)) hL.buf (by omega)
  have hB := AtO.edge (B := d98) (σs := σ2e) (bl' := fun _ ↦ vblk tp 48 cap)
    (P' := fun _ d ↦ ∀ j (h : j < ts.size), j ≠ i → j + 1 < ts.size → TermAt d (off tp (48 * j)) ts[j])
    C hA hA.m hA.pc k1 k2 fun σ' H' ↦ by
      rw [show blks 3 d98 (gOf σ2e (c98.envAt k g st.data)) = [(off tp (48 * i), 48), (off tp (48 * (ts.size - 1)), 48)] from
        congrArg₂ (fun a b ↦ [(a, 48), (b, 48)]) p42 p47]
      refine H'.move .rfl (R.opIn2 (by omega) (by omega) (by omega)) fun d hd j hj n1 n2 ↦
        term_move (hx j hj n1) fun o ho ↦ ?_
      obtain ⟨o1, o2⟩ := R.other (e := j) (e' := i) (by omega) (by omega) n1 ho
      obtain ⟨-, o3⟩ := R.other (e := j) (e' := ts.size - 1) (by omega) (by omega) (by omega) ho
      refine hd _ o1 fun ⟨b, hb, h⟩ ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact o2 h
      · exact o3 h
  have gn : ∀ j ∈ [30, 40, 33, 44, 5], gOf σ2e (c98.envAt k g st.data) j = g j := fun j hj ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> rfl
  generalize gOf σ2e (c98.envAt k g st.data) = g1 at hB p42 p47 gn
  have e40 : g1 40 = tp := (gn 40 (by decide)).trans hL.buf
  have e33 : g1 33 = BitVec.ofNat 64 ts.size := (gn 33 (by decide)).trans hL.len
  have e44 : g1 44 = BitVec.ofNat 64 i := (gn 44 (by decide)).trans h44
  have r3 : (d98.regions g1)[3]? = some (off tp (48 * i), 48) := congrArg (fun a ↦ some (a, 48)) p42
  have r4 : (d98.regions g1)[4]? = some (off tp (48 * (ts.size - 1)), 48) := congrArg (fun a ↦ some (a, 48)) p47
  have b3 : (d98.envAt k g1 st.data).base 3 = off tp (48 * i) := Env.base_eq r3
  have b4 : (d98.envAt k g1 st.data).base 4 = off tp (48 * (ts.size - 1)) := Env.base_eq r4
  have hpr : pred.eval (d98.envAt k g1 st.data) = BitVec.ofNat 64 (ts.size - 1) := pred_eval e33 (by omega) (by omega)
  have hB2 := AtO.ali (AtO.learnLd hB r4 (os := [0, 8, 16, 24, 32, 40]) (by decide)) (alE (.var 44) 3 ++ alE pred 4)
    fun q hq ↦ (List.mem_append.mp hq).elim
      (alE_ok (env := d98.envAt k g1 st.data) (x := .var 44) (e := i) e44 e40 (by omega) b3 q)
      (alE_ok (env := d98.envAt k g1 st.data) (x := pred) hpr e40 (by omega) b4 q)
  refine At2.walk hp hB2 (cuts := []) (jt := J) w98 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  have h0 := hx (ts.size - 1) (by omega) (by omega)
  rw [getElem_eq_getD (by omega) default] at h0
  have hlt := term_move h0 (copied hB2.wf hm r3 r4 k4)
  exact fin C hB2 hm hpc k3 k5 rfl ((gn 30 (by decide)).trans hL.cap) e40
    ((pred_eval e33 (by omega) (by omega)).trans (by rw [hsz])) R' fun h ↦ hadd ▸ arr_drop (by omega) h fun _ ↦ hlt

/-- **The element found.** -/
theorem found_step (hp : Placed code k) (C : (pm rt S σ m gv r0).Ok) (R : Room ts.size tp cap) (hi : i < ts.size)
    (hs : ts[i].1 = t.1) (hno : ∀ j (h : j < ts.size), j < i → ts[j].1 ≠ t.1)
    (hA : AtO (pm rt S σ m gv r0) k 3 [1] c85 (fun _ ↦ vblk tp 48 cap) (FoundP ts t tp cap i) g st) :
    Eventually (step1 Host.exe) (Done Stp rt S σ m gv ts t) st := by
  obtain ⟨-, σ1, H⟩ := hA.p
  obtain ⟨hL, h44, ha⟩ := H.box _ fun _ _ _ ↦ rfl
  have hadd := addTerm_found hi hs hno
  have hle := R.le
  have htop := R.top
  have hck := ck85
  simp only [eg, Bool.and_eq_true] at hck
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4, k5⟩, k6⟩, k7⟩ := hck
  have p42 : gOf σ1e (c85.envAt k g st.data) 42 = off tp (48 * i) :=
    place_eval (x := .var 44) (env := c85.envAt k g st.data) h44 hL.buf (by omega)
  have hB := AtO.edge (B := d85) (σs := σ1e) (bl' := fun _ ↦ vblk tp 48 cap) (P' := fun _ d ↦ ArrX d tp ts i)
    C hA hA.m hA.pc k1 k2 fun σ' H' ↦ by
      rw [show blks 3 d85 (gOf σ1e (c85.envAt k g st.data)) = [(off tp (48 * i), 48)] from congrArg (fun a ↦ [(a, 48)]) p42]
      exact H'.move .rfl (R.opIn1 (by omega)) fun d hd ↦ (ha.x i).move R (by omega) fun a ha hn ↦
        hd a ha fun h ↦ hn (inRegions_one.mp h)
  have gn : ∀ j, j ≠ 42 → gOf σ1e (c85.envAt k g st.data) j = g j := fun j hj ↦ by
    unfold gOf sv σ1e
    rw [List.lookup_cons, show (j == 42) = false from by simpa using hj]
    rfl
  generalize gOf σ1e (c85.envAt k g st.data) = g1 at hB p42 gn
  have hL1 : Ld ts.size t tp cap g1 := hL.congr fun j hj ↦ gn j (by rintro rfl; revert hj; decide)
  have e44 : g1 44 = BitVec.ofNat 64 i := (gn 44 (by decide)).trans h44
  have r3 : (d85.regions g1)[3]? = some (off tp (48 * i), 48) := congrArg (fun a ↦ some (a, 48)) p42
  have b3 : (d85.envAt k g1 st.data).base 3 = off tp (48 * i) := Env.base_eq r3
  have hB2 := AtO.ali (AtO.learnLd hB r3 (os := [0, 8, 16]) (by decide)) (alE (.var 44) 3)
    (alE_ok (env := d85.envAt k g1 st.data) (x := .var 44) (e := i) e44 hL1.buf (by omega) b3)
  have htm := ha i hi
  have hlo := (term_loads (env := d85.envAt k g1 st.data) (r := 3) (v := ts[i]) (by rw [b3]; exact htm)).2.2
  -- the sum's limbs
  have hxs : ∀ j < 3, (xs j).eval (d85.envAt k g1 st.data) = BitVec.ofNat 64 (limbW (ts[i].2 + t.2) j) := fun j hj ↦ by
    have hc := hL1.coef j hj
    have hl := hlo j hj
    rw [limbW_add, ← xor_ofNat (limbW_lt _ _) (limbW_lt _ _), ← hl, ← hc]
    have hxor : ∀ a b : BitVec 64, BinOp.apply .xor .W64 a b = a ^^^ b := fun a b ↦ by simp [BinOp.apply, low, ext]
    interval_cases j
    · show BinOp.apply .xor .W64 (g1 53) ((d85.envAt k g1 st.data).load 3 24 8) = _
      rw [hxor, BitVec.xor_comm]
    · show BinOp.apply .xor .W64 (g1 54) ((d85.envAt k g1 st.data).load 3 32 8) = _
      rw [hxor, BitVec.xor_comm]
    · show BinOp.apply .xor .W64 ((d85.envAt k g1 st.data).load 3 40 8) (g1 55) = _
      rw [hxor]
  have hzero : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 (xs 1) (xs 0)) (xs 2)) (.lit 0))).eval
      (d85.envAt k g1 st.data) = b → (ts[i].2 + t.2 = 0 ↔ b = false) := fun {b} h ↦ by
    have h3 := cmp_iff (neg_eval h)
    have h4 : BinOp.apply .or .W64 (BinOp.apply .or .W64 ((xs 1).eval (d85.envAt k g1 st.data))
      ((xs 0).eval (d85.envAt k g1 st.data))) ((xs 2).eval (d85.envAt k g1 st.data)) = BitVec.ofNat 64 0 ↔ (!b) = true := h3
    have hor : ∀ a b : BitVec 64, BinOp.apply .or .W64 a b = a ||| b := fun a b ↦ by simp [BinOp.apply, low, ext]
    have hz : ∀ j, BitVec.ofNat 64 (limbW (ts[i].2 + t.2) j) = 0#64 ↔ limbW (ts[i].2 + t.2) j = 0 := fun j ↦
      ⟨fun e ↦ ofNat_inj (limbW_lt _ _) (by decide) e, fun e ↦ by rw [e]⟩
    rw [hxs 0 (by decide), hxs 1 (by decide), hxs 2 (by decide), hor, hor, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff,
      hz, hz, hz] at h4
    rw [eq_zero_iff, show (b = false) ↔ (!b) = true by cases b <;> simp, ← h4]
    exact ⟨fun h ↦ ⟨⟨h 1 (by decide), h 0 (by decide)⟩, h 2 (by decide)⟩, fun ⟨⟨h1, h0⟩, h2⟩ k hk ↦ by
      interval_cases k <;> assumption⟩
  refine At2.walk hp hB2 (cuts := cuts) (jt := J) w85 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, fun st1 ⟨hm, hc0, hpc⟩ ↦ ?_, trivial⟩
  · -- the sum in place
    have hne : ts[i].2 + t.2 ≠ 0 := fun e ↦ nomatch (hzero hc0.1).mp e
    rw [ite_eq_right hne] at hadd
    have hsz : (addTerm ts t).size = ts.size := by rw [hadd]; simp
    refine fin C hB2 hm hpc k3 k7 rfl hL1.cap hL1.buf (hL1.len.trans (by rw [hsz])) (by rw [hsz]; exact R) fun h ↦ ?_
    rw [hadd]
    refine arr_set h ?_
    have hmv : Moved st.data.dmem (off tp (48 * i)) st1.data.dmem (off tp (48 * i)) 24 := fun o ho ↦
      kept_bytes (lim := [(3, 24, 48)]) hB2.wf hm (by decide +kernel) fun ⟨q, hq, b, n, hb, h1, h2⟩ ↦ by
        obtain rfl := List.mem_singleton.mp hq
        have hb : (d85.regions g1)[3]? = some (b, n) := hb
        rw [r3] at hb
        cases hb
        dsimp only at h1 h2
        obtain ⟨q1, q2⟩ := R.addr (e := i) (by omega)
        have e1 : (off tp (48 * i) + BitVec.ofNat 64 o).toNat = (off tp (48 * i)).toNat + o :=
          NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
        omega
    have hu := term_coef (s := ts[i].1) (c := ts[i].2) (c' := ts[i].2 + t.2) htm hmv (usize_e fun j hj ↦ ?_)
    · rwa [hs] at hu
    · have h1 : UsizeAt st1.data.dmem (off (off tp (48 * i)) (24 + 8 * j)) ((xs j).eval (d85.envAt k g1 st.data)).toNat :=
        wrote (v := xs j) hm r3 k6 (o := 24 + 8 * j) (by interval_cases j <;> simp) (by omega)
      rw [hxs j hj, ofNat_toNat_lt (limbW_lt _ _)] at h1
      rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h1
  · have he : ts[i].2 + t.2 = 0 := (hzero hc0.1).mpr rfl
    rw [ite_eq_left he] at hadd
    have hD := AtO.edge (B := c98) (σs := []) (bl' := fun _ ↦ vblk tp 48 cap) (P' := DropP ts t tp cap i) C hB2 hm hpc k4 k5
      fun σ' H' ↦ H'.move .rfl opIn_nil fun d hd ↦ ⟨hL1, e44, H'.box d fun a ha _ ↦ hd a ha inRegions_nil⟩
    rcases Nat.lt_or_ge (i + 1) ts.size with h | h
    · exact drop_move hp C R h hadd hD
    · exact drop_last hp C R (by omega) hadd hD

/-- **The append with room.** -/
theorem room_step (hp : Placed code k) (C : (pm rt S σ m gv r0).Ok) (R : Room ts.size tp cap) (hlt : ts.size < cap)
    (hadd : addTerm ts t = ts.push t)
    (hA : AtO (pm rt S σ m gv r0) k 3 [1] c35 (fun _ ↦ vblk tp 48 cap) (EndP ts t tp cap) g st) :
    Eventually (step1 Host.exe) (Done Stp rt S σ m gv ts t) st := by
  obtain ⟨-, σ1, H⟩ := hA.p
  obtain ⟨hL, ha⟩ := H.box _ fun _ _ _ ↦ rfl
  have htop := R.top
  have h63 := R.lt
  have hsz : (addTerm ts t).size = ts.size + 1 := by rw [hadd, Array.size_push]
  have R' : Room (addTerm ts t).size tp cap := ⟨by omega, R.lt, R.ne, R.al, R.top⟩
  have hck := ck35
  simp only [eg, Bool.and_eq_true] at hck
  obtain ⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, -⟩, -⟩ := hck
  have p42 : gOf σ3e (c35.envAt k g st.data) 42 = off tp (48 * ts.size) :=
    place_eval (x := .var 33) (env := c35.envAt k g st.data) hL.len hL.buf (by omega)
  have hB := AtO.edge (B := d35) (σs := σ3e) (bl' := fun _ ↦ vblk tp 48 cap) (P' := fun _ d ↦ Arr d tp ts)
    C hA hA.m hA.pc k1 k2 fun σ' H' ↦ by
      rw [show blks 3 d35 (gOf σ3e (c35.envAt k g st.data)) = [(off tp (48 * ts.size), 48)] from congrArg (fun a ↦ [(a, 48)]) p42]
      exact H'.move .rfl (R.opIn1 hlt) fun d hd j hj ↦ (ha.x ts.size).move R hlt (fun a ha hn ↦
        hd a ha fun h ↦ hn (inRegions_one.mp h)) j hj (by omega)
  have gn : ∀ j, j ≠ 42 → gOf σ3e (c35.envAt k g st.data) j = g j := fun j hj ↦ by
    unfold gOf sv σ3e
    rw [List.lookup_cons, show (j == 42) = false from by simpa using hj]
    rfl
  generalize gOf σ3e (c35.envAt k g st.data) = g1 at hB p42 gn
  have hL1 : Ld ts.size t tp cap g1 := hL.congr fun j hj ↦ gn j (by rintro rfl; revert hj; decide)
  have r3 : (d35.regions g1)[3]? = some (off tp (48 * ts.size), 48) := congrArg (fun a ↦ some (a, 48)) p42
  have b3 : (d35.envAt k g1 st.data).base 3 = off tp (48 * ts.size) := Env.base_eq r3
  have hB2 := AtO.ali hB (alE (.var 33) 3)
    (alE_ok (env := d35.envAt k g1 st.data) (x := .var 33) (e := ts.size) hL1.len hL1.buf (by omega) b3)
  refine At2.walk hp hB2 (cuts := []) (jt := J) w35 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  have hn : (Sym.bin .add .W64 (.var 33) (.lit 1)).eval (d35.envAt k g1 st.data) = BitVec.ofNat 64 (addTerm ts t).size := by
    show BinOp.apply .add .W64 (g1 33) (BitVec.ofNat 64 1) = _
    rw [add_eq, hL1.len, ← BitVec.ofNat_add, hsz]
  refine fin C hB2 hm hpc k3 k5 rfl hL1.cap hL1.buf hn R' fun h ↦ ?_
  simp only [el, List.mapIdx_cons, List.mapIdx_nil, List.all_cons, List.all_nil, Bool.and_eq_true] at k4
  obtain ⟨w0, w1, w2, w3, w4, w5, -⟩ := k4
  have e : ∀ {o j : Nat}, wordOk [] [] a35.toCut a35.toCut w35.S0 ⟨3, o, 8, .var j⟩ = true →
      UsizeAt st1.data.dmem (off (off tp (48 * ts.size)) o) (g1 j).toNat := fun hw ↦ leafWord (A := a35) (st := st) hm hw r3
  have hc : ∀ j < 3, UsizeAt st1.data.dmem (off (off tp (48 * ts.size)) (24 + 8 * j)) (limbW t.2 j) := fun j hj ↦ by
    have hh := hL1.coef j hj
    have h1 : UsizeAt st1.data.dmem (off (off tp (48 * ts.size)) (24 + 8 * j)) (g1 (53 + j)).toNat := by
      interval_cases j
      · exact e w3
      · exact e w4
      · exact e w5
    rwa [hh, ofNat_toNat_lt (limbW_lt _ _)] at h1
  have hnew : TermAt st1.data.dmem (off tp (48 * ts.size)) t := by
    have h0 := e w0
    rw [show ∀ a : BitVec 64, off a (8 * 0) = a from BitVec.add_zero] at h0
    exact term_of_words hL1.src h0 (e w1) (e w2) hc
  rw [hadd]
  intro j hj
  rw [Array.size_push] at hj
  by_cases hj' : j < ts.size
  · rw [Array.getElem_push_lt hj']
    exact h j hj'
  · obtain rfl : j = ts.size := by omega
    rw [Array.getElem_push_eq]
    exact hnew

/-- After the growth. -/
def GrewP (ts : Array Term) (t : Term) (cap : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Ld ts.size t (g 40) (g 30).toNat g ∧ (g 30).toNat = max (2 * cap) 4 ∧ 48 * (g 30).toNat < 2 ^ 63 ∧ Al8 (g 40) ∧
    Arr d (g 40) ts

/-- **The append.** -/
theorem end_step (hp : Placed code k) (C : (pm rt S σ m gv r0).Ok) (hS : Sc + 32 ≤ S) (hgr : GrowTo Stp rt Sc)
    (R : Room ts.size tp cap) (h51 : ts.size < 2 ^ 51) (hadd : addTerm ts t = ts.push t)
    (hob : ∀ a, InRange (reg m .rdi) 24 a → ¬ scratchRet m S a) (hnw : NoWrap (reg m .rdi) 24)
    (hA : AtO (pm rt S σ m gv r0) k 3 [1] c32 (fun _ ↦ vblk tp 48 cap) (EndP ts t tp cap) g st) :
    Eventually (step1 Host.exe) (Done Stp rt S σ m gv ts t) st := by
  obtain ⟨-, σ1, H1⟩ := hA.p
  obtain ⟨hL, ha⟩ := H1.box _ fun _ _ _ ↦ rfl
  have hck := ck35
  simp only [eg, Bool.and_eq_true] at hck
  obtain ⟨⟨-, k6, k7⟩, k8, k9⟩ := hck
  have hfull : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.var 33) (.var 30)).eval (c32.envAt k g st.data) = b →
      (ts.size = cap ↔ b = true) := fun {b} h ↦ by
    rw [← cmp_iff h]
    show _ ↔ g 33 = g 30
    rw [hL.len, hL.cap]
    exact ⟨fun e ↦ by rw [e], fun e ↦ ofNat_inj (by omega) (by have := R.lt; omega) e⟩
  have hb1 : (c32.regions g)[1]? = some (reg m .rdi, 24) := by
    show some (g 5, 24) = _
    rw [show g 5 = reg m .rdi from hA.fixed.regs .rdi]
  have ebase : (c32.envAt k g st.data).base 1 = reg m .rdi := Env.base_eq (env := c32.envAt k g st.data) hb1
  refine At2.walk hp hA (cuts := cuts) (jt := J) w32 ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc0, hpc⟩ ↦ ?_, trivial⟩
  · have hfl : ts.size = cap := (hfull hc0.1).mpr rfl
    have hrdi : reg st1.data .rdi = reg m .rdi := (reg_ptr hm 0 rg32 ebase).trans (BitVec.add_zero _)
    have hnw' : (reg m .rdi).toNat + 24 ≤ 2 ^ 64 := hnw
    have hct : (BitVec.ofNat 64 cap).toNat = cap := ofNat_toNat_lt (by have := R.lt; omega)
    have hsub : ∀ q, InRange (reg m .rdi) 16 q → InRange (reg m .rdi) 24 q := fun q hq ↦ by
      rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq ⊢
      omega
    have hmine : ∀ q, InRange (reg m .rdi) 16 q → (pm rt S σ m gv r0).Mine q := fun q hq ↦
      .inr ⟨(reg m .rdi, 24), List.mem_cons_self, hsub q hq⟩
    have rs32 : rsOk 32 3 c32 = true := by decide +kernel
    have lm32 : [(0, 0, 32)].all (limOk 32 3 [1] c32) = true := by decide +kernel
    have hH := hA.leaf C rs32 (lim := [(0, 0, 32)]) lm32 (by decide +kernel) hm H1
    have hwd : ([⟨1, 0, 8, .var 30⟩, ⟨1, 8, 8, .var 40⟩] : List Write).all (wordOk [] [] c32.toCut c32.toCut w32.S0) = true := by
      decide +kernel
    have hw0 : UsizeAt st1.data.dmem (reg m .rdi) cap := by
      have := leafWord (st := st) (r := 1) (o := 0) (v := .var 30) hm (List.all_eq_true.mp hwd _ (by simp)) hb1
      rwa [show ∀ a : BitVec 64, off a 0 = a from BitVec.add_zero, show Sym.eval (c32.envAt k g st.data) (.var 30) = _ from hL.cap,
        hct] at this
    have hwq : UsizeAt st1.data.dmem (off (reg m .rdi) 8) tp.toNat := by
      have := leafWord (st := st) (r := 1) (o := 8) (v := .var 40) hm (List.all_eq_true.mp hwd _ (by simp)) hb1
      rwa [show Sym.eval (c32.envAt k g st.data) (.var 40) = _ from hL.buf] at this
    refine Eventually.bind (AtO.grown (B := c111) (n := 48) (keep := (BitVec.ofNat 64 cap).toNat) (c := cap) (r := 1) (o := 0)
      (jc := 30) (jp := 40) (q := tp) (a := reg m .rdi) (rest := [])
      (Pc := fun c ↦ c = max (2 * (BitVec.ofNat 64 cap).toNat) 4)
      (bl' := fun g ↦ [(g 40, 48 * (g 30).toNat)]) (P' := GrewP ts t cap)
      (Pre := fun σ' m' ↦ GrowOnePreFor 48 rt Sc σ' ⟨BitVec.ofNat 64 cap, tp⟩ m')
      C hA hm hpc (fun σ' ↦ hgr σ' _ ?_) ok32 ck32 hS (by decide) hrdi (by rw [ebase]; exact BitVec.add_zero _)
      (fun q ↦ ?_) (by have := R.lt; omega) (fun c h ↦ by omega) hmine (by rw [List.append_nil])
      (fun q hq ↦ (inRegions_nil hq).elim) (fun σ' H hrt hsp ↦ ?_)
      (fun d2 ↦ rfl) fun d2 d hcp hsz hal hby _ ↦ ?_) fun st2 h ↦ h.elim (fun ⟨g', hB⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
    · show 48 * max (2 * (BitVec.ofNat 64 cap).toNat) 4 + 8 ≤ 2 ^ 63
      omega
    · constructor
      · rintro ⟨x', hx', b, sz, hb, a1, a2⟩
        rw [List.mem_singleton] at hx'
        subst hx'
        rw [show (c32.envAt k g st.data).regions[1]? = _ from hb1] at hb
        cases hb
        simp only at a1 a2
        exact (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)
      · intro hx
        rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hx
        exact ⟨_, List.mem_singleton_self _, _, _, hb1, by simp only; omega, by simp only; omega⟩
    · have hoff' : ∀ q, InRange (reg m .rdi) 16 q → ¬ scratchRet st1.data Sc q := fun q hq hs ↦
        hob q (hsub q hq) (C.callee_stack hsp hS hs)
      obtain ⟨p1, p2, p3, p4, p5⟩ := H.rawPre C hsp hS (by show 8 ≤ 32; decide) (c := cap) (n := 48) (a := reg m .rdi)
        (by unfold NoWrap; omega) (fun q hq ↦ ⟨hmine q hq, hoff' q hq⟩) hw0 hwq fun b hb ↦ hb
      refine ⟨.of (by rw [hsp]; exact C.al) H.df, hrt, by rw [hrdi]; exact p1, ?_, p2, ?_, ?_, ?_⟩
      · show 48 * (BitVec.ofNat 64 cap).toNat < 2 ^ 63
        omega
      · rw [hrdi]
        exact p3
      · rw [hrdi]
        exact p4
      · rw [hrdi]
        exact p5
    · have hrt := R.top
      obtain ⟨-, D⟩ := hH.box _ fun _ _ _ ↦ rfl
      have hcp' : _ = max (2 * (BitVec.ofNat 64 cap).toNat) 4 := hcp
      rw [hct] at hcp'
      refine ⟨⟨(BitVec.ofNat_toNat ..).symm ▸ (BitVec.setWidth_eq _).symm, rfl, hL.len, hL.src, fun j hj ↦ by
        interval_cases j <;> exact hL.coef _ (by decide)⟩, hcp', hsz, hal, fun i hi ↦
        term_move (D i hi) fun o ho ↦ ?_⟩
      rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine (hby (48 * i + o) (by rw [hct]; omega) (fun _ hx ↦ nomatch hx) (by omega)).trans ?_
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hH.block_byte (a := tp + BitVec.ofNat 64 (48 * i + o)) (by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        exact R.mem (e := i) (by omega) (inRange_base ho))).1
      rw [hv]
      rfl
    · obtain ⟨-, σ2, H2⟩ := hB.p
      obtain ⟨hL2, g30, g48, hal, -⟩ := H2.box _ fun _ _ _ ↦ rfl
      have hlv := (H2.apart.2.2 _ (H2.block (b := (g' 40, 48 * (g' 30).toNat)) (List.mem_singleton_self _)))
      have R2 : Room ts.size (g' 40) (g' 30).toNat := ⟨by omega, by omega, hlv.2.2.1, hal, hlv.2.2.2.2.2⟩
      refine At2.walk hp hB (cuts := cuts) (jt := J) w111 ⟨trivial, trivial⟩ ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
      refine room_step hp C R2 (by omega) hadd (AtO.edge (B := c35) (σs := []) (bl' := fun _ ↦ vblk (g' 40) 48 (g' 30).toNat)
        (P' := EndP ts t (g' 40) (g' 30).toNat) C hB hm3 hpc3 k8 k9 fun σ' H' ↦ ?_)
      refine H'.move (.of_eq (vblk_pos (by omega))) opIn_nil fun d hd ↦ ?_
      obtain ⟨-, -, -, -, h5⟩ := H'.box d fun a ha _ ↦ hd a (by rw [vblk_pos (by omega)]; exact ha) inRegions_nil
      exact ⟨hL2, h5⟩
  · have hne : ts.size ≠ cap := fun e ↦ nomatch (hfull hc0.1).mp e
    refine room_step hp C R (by have := R.le; omega) hadd (AtO.edge (B := c35) (σs := []) (bl' := fun _ ↦ vblk tp 48 cap)
      (P' := EndP ts t tp cap) C hA hm hpc k6 k7 fun σ' H' ↦ H'.move .rfl opIn_nil fun d hd ↦
        H'.box d fun a ha _ ↦ hd a ha inRegions_nil)

end

#guard_axioms found_step
#guard_axioms end_step

end ProverAsm.Bus.X64.LeafFns.Add
