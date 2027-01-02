module

public import ProverAsm.Bus.X64.LeafFns.Form.Steps
import all ProverAsm.Bus.X64.LeafFns.Form.Cuts
import ProverAsm.Contract.Prove.ImageTransform
import ProverAsm.Heavy

/-!
# `leaf::accumulate_form`: the arms of `Col`, `Scaled` and `Prod`

- `col_arm`, `scaled_arm`: by `coef_open` and `coef_close`;
- `app_step`: the append of a product to a list with room; `prod_arm`: `Prod`, the list grown when it is full.
-/

namespace ProverAsm.Bus.X64.LeafFns.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.RawVec
open ProverAsm.Contract.Prove.EntryImage (inRange_base)
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LeafFns.Mul
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff SpecTo GrowTo blockGrowOneSym blks vblk leafWord inRegions_nil inRegions_append)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq load_usize)
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Balance (Coord BusForm)
open ProverAsm.Bus.X64.Balance.Steps (limbW limbW_lt limbW_add xor_ofNat e_usize usize_e)
open ProverAsm.Bus.X64.LeafFns.Push (off_off load_K)
open ProverAsm.Bus.X64.LeafFns.Add (ofNat_toNat_lt)
open ProverX64V3Clmul.Bus.LeafAccumulateForm

set_option linter.unusedSectionVars false

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ : RtState} {m : MachineData} {gv r0 : List Blk}
  {c : Coord} {w : E} {base : Nat} {f : BusForm} {h : Hd} {pp pp0 : BitVec 64} {cap cap0 : Nat} {inputs : BitVec 64 → Prop}
  {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState} {t : Nat}

/-! ## `Col` and `Scaled` -/

/-- The bases of an open arm's regions. -/
theorem open_bases {i : Nat} {g1 : Nat → BitVec 64} {d : MachineData} (hA : AtO (pa rt S σ m gv r0) k 6 [1] (arm t) (blF h) (HdF h pp cap f) g st)
    (hr : (armA t).regions g1 = (arm t).regions g ++ [(off h.cp (24 * i), 24)]) : ((armA t).envAt k g1 d).base 2 = reg m .rsi ∧
      ((armA t).envAt k g1 d).base 3 = reg m .rdi ∧ ((armA t).envAt k g1 d).base 6 = off h.cp (24 * i) := by
  obtain ⟨-, -, r2, r3⟩ := regs_at hA
  have get : ∀ {j b}, ((arm t).regions g)[j]? = some b → ((armA t).regions g1)[j]? = some b := fun {j b} h ↦ by
    rw [hr, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
    exact h
  exact ⟨Env.base_eq (get r2), Env.base_eq (get r3), Env.base_eq (n := 24) (show ((armA t).regions g1)[6]? = _ by rw [hr]; rfl)⟩

theorem base_reg (hA : AtO (pa rt S σ m gv r0) k 6 [1] (arm t) (blF h) (HdF h pp cap f) g st) (hbase : (reg m .rdx).toNat = base) : g 3 = BitVec.ofNat 64 base := by
  rw [← hbase, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hA.fixed.regs .rdx

/-- What `Array.modify` changes. -/
theorem modify_ok {cs : Array E} {i : Nat} {u : E → E} : (cs.modify i u).size = cs.size ∧ (∀ j (h1 : j < cs.size) (h2 : j < (cs.modify i u).size), j ≠ i → (cs.modify i u)[j] = cs[j]) ∧
    ∀ (h1 : i < cs.size) (h2 : i < (cs.modify i u).size), (cs.modify i u)[i] = u cs[i] := by
  refine ⟨Array.size_modify .., fun j h1 h2 hj ↦ ?_, fun h1 h2 ↦ ?_⟩
  · rw [Array.getElem_modify, ite_eq_right (Ne.symm hj)]
  · rw [Array.getElem_modify, ite_eq_left rfl]

theorem col_arm {i : Nat} (F : Fy (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) inputs) (hw : BytesAt m.dmem (reg m .rsi) w.toBytes) (hp : Placed code k)
    (hbase : (reg m .rdx).toNat = base) (hc : Balance.CoordAt st.data.dmem (reg m .rdi) (.col i)) (hb : base ≤ i) (hi : i < base + h.n)
    (hA : AtO (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] (arm 1) (blF h) (HdF h pp cap f) g st) :
    Eventually (step1 Host.exe) (Done Stp rt S σ m h pp cap { f with coeffs := f.coeffs.modify (i - base) (· + w) }) st := by
  have H := now hA
  have b3 : ((arm 1).envAt k g st.data).base 3 = reg m .rdi := Env.base_eq (regs_at hA).2.2.2
  have l8 := load_usize (env := (arm 1).envAt k g st.data) (r := 3) (off := 8) (by rw [b3]; exact hc.2)
  have hx : ix.eval ((arm 1).envAt k g st.data) = BitVec.ofNat 64 (i - base) := ix_eval l8 (base_reg hA hbase) hb hc.2.1
  have hin : i - base < h.n := by omega
  obtain ⟨g1, hne, hr, hB⟩ := coef_open (.inl rfl) F.ok hin hx hA
  obtain ⟨c2, c3, c6⟩ := open_bases (d := st.data) hA hr
  have l8' := load_usize (env := (armA 1).envAt k g1 st.data) (r := 3) (off := 8) (by rw [c3]; exact hc.2)
  have hx' : ix.eval ((armA 1).envAt k g1 st.data) = BitVec.ofNat 64 (i - base) := ix_eval l8' ((hne 3 (by decide)).trans (base_reg hA hbase)) hb hc.2.1
  have hn : g1 62 = BitVec.ofNat 64 h.n := (hne 62 (by decide)).trans H.n
  have hn64 : h.n < 2 ^ 64 := by have := H.hd.le; have := H.hd.lt; omega
  have hk := ckC
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨k1, k2⟩, -⟩, -⟩ := hk
  refine At2.walk hp hB (cuts := cuts) (jt := J) w1 ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨_, hc0, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd (bound_eval hx' hn hin hn64 hc0.1) (by decide)
  · obtain ⟨-, σ1, H1⟩ := hA.p
    have hl := w_loads F hw H1 (env := (armA 1).envAt k g1 st.data) rfl c2
    have hsz : i - base < f.coeffs.size := by rw [H.hd.size]; exact hin
    have he : ∀ l < 3, (Sym.load 6 (8 * l) 8).eval ((armA 1).envAt k g1 st.data) = BitVec.ofNat 64 (limbW f.coeffs[i - base] l) := fun l hl ↦
      load_usize (by rw [c6]; exact e_usize (H.es _ hsz) hl)
    obtain ⟨m1, m2, m3⟩ := modify_ok (cs := f.coeffs) (i := i - base) (u := (· + w))
    exact coef_close (x := f.coeffs[i - base] + w) (cs := c1) (.inr (.inl rfl)) hp F.ok hin hA hne hr hB hm hpc k1 k2 (fun l hl3 ↦ by
      rw [limbW_add, ← xor_ofNat (limbW_lt _ _) (limbW_lt _ _), ← he l hl3, ← hl l hl3]
      exact xor64 _ _) ⟨rfl, rfl, m1⟩ m2 (m3 hsz)

theorem scaled_arm {i : Nat} {v : K} (F : Fy (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) inputs) (hw : BytesAt m.dmem (reg m .rsi) w.toBytes) (hp : Placed code k)
    (hbase : (reg m .rdx).toNat = base) (hc : Balance.CoordAt st.data.dmem (reg m .rdi) (.scaled i v)) (hb : base ≤ i) (hi : i < base + h.n)
    (hA : AtO (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] (arm 2) (blF h) (HdF h pp cap f) g st) :
    Eventually (step1 Host.exe) (Done Stp rt S σ m h pp cap { f with coeffs := f.coeffs.modify (i - base) (· + w * ofK v) }) st := by
  have H := now hA
  have b3 : ((arm 2).envAt k g st.data).base 3 = reg m .rdi := Env.base_eq (regs_at hA).2.2.2
  have l8 := load_usize (env := (arm 2).envAt k g st.data) (r := 3) (off := 8) (by rw [b3]; exact hc.2.1)
  have hx : ix.eval ((arm 2).envAt k g st.data) = BitVec.ofNat 64 (i - base) := ix_eval l8 (base_reg hA hbase) hb hc.2.1.1
  have hin : i - base < h.n := by omega
  obtain ⟨g1, hne, hr, hB⟩ := coef_open (.inr rfl) F.ok hin hx hA
  obtain ⟨c2', c3, c6⟩ := open_bases (d := st.data) hA hr
  have l8' := load_usize (env := (armA 2).envAt k g1 st.data) (r := 3) (off := 8) (by rw [c3]; exact hc.2.1)
  have hx' : ix.eval ((armA 2).envAt k g1 st.data) = BitVec.ofNat 64 (i - base) := ix_eval l8' ((hne 3 (by decide)).trans (base_reg hA hbase)) hb hc.2.1.1
  have hn : g1 62 = BitVec.ofNat 64 h.n := (hne 62 (by decide)).trans H.n
  have hn64 : h.n < 2 ^ 64 := by have := H.hd.le; have := H.hd.lt; omega
  have hk := ckC
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨-, k1⟩, k2⟩ := hk
  refine At2.walk hp hB (cuts := cuts) (jt := J) w2 ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨_, hc0, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd (bound_eval hx' hn hin hn64 hc0.1) (by decide)
  · obtain ⟨-, σ1, H1⟩ := hA.p
    have hl := w_loads F hw H1 (env := (armA 2).envAt k g1 st.data) rfl c2'
    have hsz : i - base < f.coeffs.size := by rw [H.hd.size]; exact hin
    have he : ∀ l < 3, (Sym.load 6 (8 * l) 8).eval ((armA 2).envAt k g1 st.data) = BitVec.ofNat 64 (limbW f.coeffs[i - base] l) := fun l hl ↦
      load_usize (by rw [c6]; exact e_usize (H.es _ hsz) hl)
    have hv := load_K (env := (armA 2).envAt k g1 st.data) c3 hc.2.2
    obtain ⟨m1, m2, m3⟩ := modify_ok (cs := f.coeffs) (i := i - base) (u := (· + w * ofK v))
    exact coef_close (x := f.coeffs[i - base] + w * ofK v) (cs := c2) (.inr (.inr (.inl rfl))) hp F.ok hin hA hne hr hB hm hpc k1 k2
      (eval_mulLk (ws := wS) (ks := fun l ↦ .load 6 (8 * l) 8) hl hv he) ⟨rfl, rfl, m1⟩ m2 (m3 hsz)

/-! ## `Prod` -/

/-- The new product's words, in the ghosts. -/
structure New (q : Nat × Nat × E) (g : Nat → BitVec 64) : Prop where
  a : g 50 = BitVec.ofNat 64 q.1 ∧ q.1 < 2 ^ 64
  b : g 51 = BitVec.ofNat 64 q.2.1 ∧ q.2.1 < 2 ^ 64
  c : ∀ l < 3, g (56 + l) = BitVec.ofNat 64 (limbW q.2.2 l)

theorem New.congr {q : Nat × Nat × E} {g g' : Nat → BitVec 64} (N : New q g) (hg : ∀ j ∈ [50, 51, 56, 57, 58], g' j = g j) : New q g' :=
  ⟨⟨(hg 50 (by decide)).trans N.a.1, N.a.2⟩, ⟨(hg 51 (by decide)).trans N.b.1, N.b.2⟩, fun l hl ↦ (hg (56 + l) (by interval_cases l <;> decide)).trans (N.c l hl)⟩

/-- At the append. -/
@[expose] def AppP (h : Hd) (pp0 : BitVec 64) (cap0 : Nat) (f : BusForm) (q : Nat × Nat × E) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  HdF h pp0 cap0 f g d ∧ New q g ∧ f.prods.length < (g 30).toNat

/-- **The append.** -/
theorem app_step {q : Nat × Nat × E} (hp : Placed code k) (C : (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0).Ok)
    (hA : AtO (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] app (blF h) (AppP h pp cap f q) g st) :
    Eventually (step1 Host.exe) (Done Stp rt S σ m h pp cap { f with prods := f.prods ++ [q] }) st := by
  obtain ⟨H, N, hlt⟩ := now hA
  have hc63 := H.buf.lt
  generalize hL : f.prods.length = L at hlt
  have hpl : ple.eval (app.envAt k g st.data) = off (g 40) (40 * L) := (place_eval (env := app.envAt k g st.data) (s := 4) (bs := .var 40) (x := .var 33) (b := g 40) (H.len.trans (by rw [hL])) rfl).trans
    (by rw [show (1 + 4) * 8 * L = 40 * L by omega])
  have hk := ckP
  simp only [Bool.and_eq_true] at hk
  have hO := hk.2
  simp only [eg, Bool.and_eq_true] at hO
  have hg : gOf σA (app.envAt k g st.data) 42 = off (g 40) (40 * L) := hpl
  have hne : ∀ j, j ≠ 42 → gOf σA (app.envAt k g st.data) j = g j := fun j hj ↦ by
    unfold gOf sv σA
    rw [List.lookup_cons, show (j == 42) = false from by simpa using hj]
    rfl
  have hB := AtO.edge (B := appO) (σs := σA) (bl' := blF h) (P' := fun _ _ ↦ True) C hA hA.m hA.pc hO.1 hO.2 fun σ' H' ↦ by
    rw [show blks 6 appO (gOf σA (app.envAt k g st.data)) = [(off (g 40) (40 * L), 40)] from congrArg (fun a ↦ [(a, 40)]) hg, blF_congr (hne 30 (by decide)) (hne 40 (by decide))]
    have hmem : (g 40, 40 * (g 30).toNat) ∈ blF h g := List.mem_append_left _ (by rw [vblk_pos (by omega)]; exact List.mem_singleton_self _)
    exact H'.move .rfl (part_open (b := (g 40, 40 * (g 30).toNat)) (o := 40 * L) (n := 40) H' (by decide) (by show 40 * L + 40 ≤ 40 * (g 30).toNat; omega) hmem).1 fun _ _ ↦ trivial
  generalize gOf σA (app.envAt k g st.data) = g1 at hB hg hne
  have r6 : (appO.regions g1)[6]? = some (off (g 40) (40 * L), 40) := congrArg (fun a ↦ some (a, 40)) hg
  have b6 : (appO.envAt k g1 st.data).base 6 = off (g 40) (40 * L) := Env.base_eq r6
  have hB2 : AtO (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] appA (blF h) (fun _ _ ↦ True) g1 st := AtO.ali hB [(ple, 6, 0)] fun q hq ↦ by
    obtain rfl := List.mem_singleton.mp hq
    have e1 := place_eval (env := appO.envAt k g1 st.data) (s := 4) (bs := .var 40) (x := .var 33) (b := g 40) (i := L) (((hne 33 (by decide)).trans H.len).trans (by rw [hL])) (hne 40 (by decide))
    rw [show (1 + 4) * 8 * L = 40 * L by omega] at e1
    refine e1.trans ?_
    show _ = Env.base _ 6 + BitVec.ofInt 64 0
    rw [b6]
    exact (BitVec.add_zero _).symm
  have hkQ := ckQ
  simp only [eg, Bool.and_eq_true] at hkQ
  obtain ⟨⟨k1, k2⟩, k3⟩ := hkQ
  have N1 : New q g1 := N.congr fun j hj ↦ hne j (by rintro rfl; revert hj; decide)
  have H1 : HdF h pp cap f g1 st.data.dmem := H.congr fun j hj ↦ hne j (by rintro rfl; revert hj; decide)
  refine At2.walk hp hB2 (cuts := cuts) (jt := J) wP ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have wd : ∀ {o v x}, (o, x) ∈ pw → o + 8 ≤ 40 → x.eval (appO.envAt k g1 st.data) = BitVec.ofNat 64 v → v < 2 ^ 64 → UsizeAt st1.data.dmem (off (off (g 40) (40 * L)) o) v :=
    fun {o v x} hx ho he hv ↦ by
      have := wrote hm (env := appA.envAt k g1 st.data) r6 k3 hx ho
      rwa [show x.eval (appA.envAt k g1 st.data) = _ from he, ofNat_toNat_lt hv] at this
  have hnew : PrAt st1.data.dmem (off (g 40) (40 * L)) q := by
    have h0 := wd (o := 0) (.head _) (by decide) N1.a.1 N1.a.2
    rw [show ∀ a : BitVec 64, off a 0 = a from BitVec.add_zero] at h0
    refine ⟨h0, wd (o := 8) (.tail _ (.head _)) (by decide) N1.b.1 N1.b.2, usize_e fun l hl ↦ ?_⟩
    rw [off_off]
    interval_cases l
    · exact wd (o := 16) (.tail _ (.tail _ (.head _))) (by decide) (N1.c 0 (by decide)) (limbW_lt _ _)
    · exact wd (o := 24) (.tail _ (.tail _ (.tail _ (.head _)))) (by decide) (N1.c 1 (by decide)) (limbW_lt _ _)
    · exact wd (o := 32) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide) (N1.c 2 (by decide)) (limbW_lt _ _)
  have hout := hm.sameOutside_within hB2.wf (show writesWithin wP.S0 [(6, 0, 40), (1, 40, 48)] = true from by
    have := k1
    simp only [edgeOk2, Bool.and_eq_true] at this
    exact this.1.1.2)
  have hlim : ∀ a, InLim (appA.envAt k g1 st.data) [(6, 0, 40), (1, 40, 48)] a → InRegions [(off (g 40) (40 * L), 40)] a ∨ InRegions (wlF m) a := fun a ⟨q, hq, b, sz', hbb, h1, h2⟩ ↦ by
    rcases List.mem_cons.mp hq with rfl | hq
    · have hbb : (appO.regions g1)[6]? = some (b, sz') := hbb
      rw [r6] at hbb
      cases hbb
      exact .inl ⟨_, List.mem_singleton_self _, (NativeRustcX64.Sym.inRange_iff (hB.wf.noWrap 6 _ _ r6)).mpr (by simp only at h1 h2; omega)⟩
    · obtain rfl := List.mem_singleton.mp hq
      have hr1 : (appO.regions g1)[1]? = some (reg m .rcx, 72) := by
        show some (g1 Reg64.rcx.idx, 72) = _
        rw [show g1 Reg64.rcx.idx = reg m .rcx from hB.fixed.regs .rcx]
      have hbb : (appO.regions g1)[1]? = some (b, sz') := hbb
      have e := hbb.symm.trans hr1
      cases e
      refine .inr ⟨(reg m .rcx, 72), List.mem_singleton_self _, (NativeRustcX64.Sym.inRange_iff (hB.wf.noWrap 1 _ _ hbb)).mpr ?_⟩
      simp only at h1 h2
      omega
  have e30 : g1 30 = g 30 := hne 30 (by decide)
  have e40 : g1 40 = g 40 := hne 40 (by decide)
  refine fin hp C (.inr (.inr (.inr (.inl rfl)))) (AtO.edge (B := done 3) (σs := σI) (bl' := blF h) (P' := HdF h pp cap { f with prods := f.prods ++ [q] }) C hB2 hm hpc k1 k2 fun σ' H' ↦ ?_)
  generalize hg2 : gOf σI (appA.envAt k g1 st.data) = g2
  have hne2 : ∀ j, j ≠ 33 → g2 j = g1 j := fun j hj ↦ by
    rw [← hg2]
    unfold gOf sv σI
    rw [List.lookup_cons, show (j == 33) = false from by simpa using hj]
    rfl
  have g33 : g2 33 = BitVec.ofNat 64 (L + 1) := by
    rw [← hg2]
    show BinOp.apply .add .W64 (g1 33) (BitVec.ofNat 64 1) = _
    rw [add_eq, H1.len, hL, ← BitVec.ofNat_add]
  have hbl : blF h g2 = blF h g1 := blF_congr (hne2 30 (by decide)) (hne2 40 (by decide))
  show HeldO _ (blF h g2) [] _ σ' _
  rw [hbl]
  have hb : blks 6 appA g1 = [(off (g 40) (40 * L), 40)] := congrArg (fun a ↦ [(a, 40)]) hg
  rw [hb] at H'
  have hmem : (g 40, 40 * (g 30).toNat) ∈ blF h g1 := List.mem_append_left _ (by rw [e30, e40, vblk_pos (by omega)]; exact List.mem_singleton_self _)
  have hpo := part_open (b := (g 40, 40 * (g 30).toNat)) (o := 40 * L) (n := 40) H' (by decide) (by show 40 * L + 40 ≤ 40 * (g 30).toNat; omega) hmem
  refine H'.move .rfl opIn_nil fun d hd ↦ ?_
  have hd : ∀ a, InRegions (blF h g1) a → d.get? a = st1.data.dmem.get? a := fun a ha ↦ hd a ha inRegions_nil
  have hwl : ∀ a, InRegions (blF h g1) a → ¬ InRegions (wlF m) a := fun a h1 h2 ↦ (C.wl a h2).2.1 (H'.block_byte h1).2.2.2
  have hcb : ∀ {o}, o < 40 * (g 30).toNat → InRegions (blF h g1) (g 40 + BitVec.ofNat 64 o) := fun ho ↦ ⟨_, hmem, inRange_base ho⟩
  have hkeep : ∀ a, InRegions (blF h g1) a → ¬ InRegions [(off (g 40) (40 * L), 40)] a → d.get? a = st.data.dmem.get? a := fun a h1 h2 ↦
    (hd a h1).trans (hout a fun hl ↦ (hlim a hl).elim h2 (hwl a h1))
  have hes : Es d h.cp f.coeffs := es_keep H.hd.size H.es fun a ha ↦ hkeep a (inRegions_append.mpr (.inr ha)) fun h2 ↦
    lists_apart H' (by rw [e30, e40, vblk_pos (by omega)]; exact ⟨_, List.mem_singleton_self _, hpo.2.2 a h2⟩) ha
  have hps : Prs d (g 40) (f.prods ++ [q]) := fun j hj ↦ by
    have hj' : j < L + 1 := by rw [List.length_append, hL] at hj; exact hj
    by_cases e : j = L
    · subst e
      have e2 : (f.prods ++ [q])[j] = q := by
        rw [List.getElem_append_right (by omega)]
        simp
      rw [e2]
      refine prAt_move hnew fun b hb ↦ ?_
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hd _ (hcb (by omega))
    · have hjl : j < f.prods.length := by omega
      rw [List.getElem_append_left hjl]
      refine prAt_move (H.prs j hjl) fun b hb ↦ ?_
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hkeep _ (hcb (by omega)) (hpo.2.1 (40 * j + b) (by show _ < 40 * (g 30).toNat; omega) (by omega))
  have hlen : (f.prods ++ [q]).length = L + 1 := by rw [List.length_append, hL]; rfl
  have htop := (H'.apart.2.2 _ (H'.block hmem)).2.2.2.2.2
  have f30 : g2 30 = g 30 := (hne2 30 (by decide)).trans e30
  have f40 : g2 40 = g 40 := (hne2 40 (by decide)).trans e40
  exact { hd := ⟨H.hd.size, H.hd.le, H.hd.lt, H.hd.ne, H.hd.al, H.hd.nw⟩
          buf := by
            rw [f30, f40]
            refine ⟨by show (f.prods ++ [q]).length ≤ _; rw [hlen]; omega, H.buf.lt, H.buf.ne, H.buf.al, ?_⟩
            show (g 40).toNat + 40 * (f.prods ++ [q]).length ≤ 2 ^ 64
            rw [hlen]
            simp only at htop
            omega
          cc := (hne2 60 (by decide)).trans H1.cc, cp := (hne2 61 (by decide)).trans H1.cp, n := (hne2 62 (by decide)).trans H1.n
          len := by rw [g33]; show _ = BitVec.ofNat 64 (f.prods ++ [q]).length; rw [hlen]
          k := fun l hl ↦ (hne2 (53 + l) (by omega)).trans (H1.k l hl)
          es := hes, prs := by rw [f40]; exact hps, same := by rw [f30, f40]; exact H.same }

/-- After the growth: the new buffer has room for `max (2 * c0) 4` products. -/
structure GrewF (h : Hd) (f : BusForm) (q : Nat × Nat × E) (c0 : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  new : New q g
  cap : (g 30).toNat = max (2 * c0) 4
  lt : 40 * (g 30).toNat < 2 ^ 63
  al : (g 40).toNat % 8 = 0
  cc : g 60 = BitVec.ofNat 64 h.cc
  cp : g 61 = h.cp
  n : g 62 = BitVec.ofNat 64 h.n
  len : g 33 = BitVec.ofNat 64 f.prods.length
  k : ∀ l < 3, g (53 + l) = BitVec.ofNat 64 (limbW f.constant l)
  es : Es d h.cp f.coeffs
  prs : Prs d (g 40) f.prods

/-- **After the growth**, to the append. -/
theorem grown_step {q : Nat × Nat × E} {c0 : Nat} (hp : Placed code k) (C : (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0).Ok) (hH : HdOk h f) (hc0 : f.prods.length = c0)
    (hA : AtO (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] grown (fun g ↦ (g 40, 40 * (g 30).toNat) :: vblk h.cp 24 h.n) (GrewF h f q c0) g st) :
    Eventually (step1 Host.exe) (Done Stp rt S σ m h pp cap { f with prods := f.prods ++ [q] }) st := by
  have hkP := ckP
  simp only [Bool.and_eq_true] at hkP
  have hk := hkP.1.2
  simp only [eg, Bool.and_eq_true] at hk
  have G := now hA
  have hcp := G.cap
  refine At2.walk hp hA (cuts := cuts) (jt := J) wG ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ app_step hp C (q := q)
    (AtO.edge (B := app) (σs := []) (bl' := blF h) (P' := AppP h pp cap f q) C hA hm hpc hk.1 hk.2 fun σ' H' ↦ ?_), trivial⟩
  have hl := H'.apart.2.2 _ (H'.block (b := (g 40, 40 * (g 30).toNat)) (.head _))
  have hbl : blF h g = (g 40, 40 * (g 30).toNat) :: vblk h.cp 24 h.n := by unfold blF; rw [vblk_pos (by omega)]; rfl
  show HeldO _ (blF h g) [] _ σ' _
  refine H'.move (.of_eq hbl) opIn_nil fun d hd ↦ ?_
  have G' : GrewF h f q c0 g d := H'.box d fun a ha _ ↦ hd a (hbl ▸ ha) inRegions_nil
  have htop := hl.2.2.2.2.2
  have hne := hl.2.2.1
  simp only at htop hne
  show AppP h pp cap f q g d
  exact ⟨⟨hH, ⟨by omega, G.lt, hne, G.al, by unfold NoWrap; omega⟩, G'.cc, G'.cp, G'.n, G'.len, G'.k, G'.es, G'.prs, fun e ↦ by omega⟩, G'.new, by omega⟩

theorem prod_arm {i j : Nat} {v : K} (F : Fy (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) inputs) (hw : BytesAt m.dmem (reg m .rsi) w.toBytes) (hp : Placed code k)
    (hgr : GrowTo Stp rt Sc) (hSc : Sc + 80 ≤ S)
    (hbase : (reg m .rdx).toNat = base) (hc : Balance.CoordAt st.data.dmem (reg m .rdi) (.prod i j v)) (hi : base ≤ i) (hj : base ≤ j) (h51 : f.prods.length < 2 ^ 51)
    (hA : AtO (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] (arm 3) (blF h) (HdF h pp cap f) g st) :
    Eventually (step1 Host.exe) (Done Stp rt S σ m h pp cap { f with prods := f.prods ++ [(i - base, j - base, w * ofK v)] }) st := by
  have C := F.ok
  have H := now hA
  obtain ⟨-, σ1, H1⟩ := hA.p
  have hc63 := H.buf.lt
  have hle := H.buf.le
  obtain ⟨rg0, rg1, rg2, rg3⟩ := regs_at hA
  have b1 : ((arm 3).envAt k g st.data).base 1 = reg m .rcx := Env.base_eq rg1
  have b3 : ((arm 3).envAt k g st.data).base 3 = reg m .rdi := Env.base_eq rg3
  have l8 := load_usize (env := (arm 3).envAt k g st.data) (r := 3) (off := 8) (by rw [b3]; exact hc.2.1)
  have l16 := load_usize (env := (arm 3).envAt k g st.data) (r := 3) (off := 16) (by rw [b3]; exact hc.2.2.1)
  have hx : ix.eval ((arm 3).envAt k g st.data) = BitVec.ofNat 64 (i - base) := ix_eval l8 (base_reg hA hbase) hi hc.2.1.1
  have hy : iy.eval ((arm 3).envAt k g st.data) = BitVec.ofNat 64 (j - base) := ix_eval l16 (base_reg hA hbase) hj hc.2.2.1.1
  have hmul : ∀ l < 3, (mulL wS (.load 3 24 8) l).eval ((arm 3).envAt k g st.data) = BitVec.ofNat 64 (limbW (w * ofK v) l) :=
    eval_mulL (w_loads F hw H1 rfl (Env.base_eq rg2)) (load_K b3 hc.2.2.2)
  have hN : ∀ {g' : Nat → BitVec 64}, (∀ j ∈ [50, 51, 56, 57, 58], g' j = gOf σP ((arm 3).envAt k g st.data) j) → New (i - base, j - base, w * ofK v) g' := fun hg ↦
    New.congr (g := gOf σP ((arm 3).envAt k g st.data)) ⟨⟨hx, by have := hc.2.1.1; show i - base < _; omega⟩, ⟨hy, by have := hc.2.2.1.1; show j - base < _; omega⟩, fun l hl ↦ by
      interval_cases l
      · exact hmul 0 (by decide)
      · exact hmul 1 (by decide)
      · exact hmul 2 (by decide)⟩ hg
  have hfull : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.var 33) (.var 30)).eval ((arm 3).envAt k g st.data) = b → (f.prods.length = (g 30).toNat ↔ b = true) := fun {b} hb ↦ by
    rw [← cmp_iff hb]
    show _ ↔ g 33 = g 30
    rw [H.len]
    have := (g 30).isLt
    constructor
    · intro e; rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · intro e
      rw [← e, ofNat_toNat_lt (by omega)]
  have hkP := ckP
  simp only [Bool.and_eq_true] at hkP
  obtain ⟨⟨p1, p2⟩, -⟩ := hkP
  refine At2.walk hp hA (cuts := cuts) (jt := J) w3 ⟨rfl, trivial, trivial⟩ ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc0, hpc⟩ ↦ ?_, trivial⟩
  · have hfl : f.prods.length = (g 30).toNat := (hfull hc0.1).mpr rfl
    have hn72 : (reg m .rcx).toNat + 72 ≤ 2 ^ 64 := hA.wf.noWrap 1 _ _ rg1
    have e24 : (off (reg m .rcx) 24).toNat = (reg m .rcx).toNat + 24 := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
    have hrdi : reg st1.data .rdi = off (reg m .rcx) 24 := reg_ptr hm 24 rgG.1 b1
    have hsub : ∀ q, InRange (off (reg m .rcx) 24) 16 q → InRange (reg m .rcx) 72 q := fun q hq ↦ by
      have hq := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      exact (NativeRustcX64.Sym.inRange_iff hn72).mpr (by omega)
    have hmine : ∀ q, InRange (off (reg m .rcx) 24) 16 q → (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0).Mine q := fun q hq ↦
      .inr ⟨(reg m .rcx, 72), List.mem_singleton_self _, hsub q hq⟩
    have hgc : (BitVec.ofNat 64 (g 30).toNat).toNat = (g 30).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine Eventually.bind (AtO.grown (B := grown) (n := 40) (keep := (BitVec.ofNat 64 (g 30).toNat).toNat) (c := (g 30).toNat) (r := 1) (o := 24)
      (jc := 30) (jp := 40) (q := g 40) (a := off (reg m .rcx) 24) (rest := vblk h.cp 24 h.n)
      (Pc := fun c ↦ c = max (2 * (BitVec.ofNat 64 (g 30).toNat).toNat) 4)
      (bl' := fun g ↦ (g 40, 40 * (g 30).toNat) :: vblk h.cp 24 h.n) (P' := GrewF h f (i - base, j - base, w * ofK v) (g 30).toNat)
      (Pre := fun σ' m' ↦ GrowOnePreFor 40 rt Sc σ' ⟨BitVec.ofNat 64 (g 30).toNat, g 40⟩ m')
      C hA hm hpc (fun σ' ↦ hgr σ' _ ?_) okG ckG hSc (by decide) hrdi (by rw [b1])
      (fun q ↦ ?_) (g 30).isLt (fun c h ↦ by omega) hmine .rfl
      (fun q hq ↦ (inRegions_nil hq).elim) (fun σ' H' hrt hsp ↦ ?_)
      (fun d2 ↦ rfl) fun d2 d hcp hsz hal hby hrs ↦ ?_) fun st2 h' ↦ h'.elim (fun ⟨g', hB⟩ ↦ grown_step hp C H.hd hfl hB) fun h' ↦ .done _ (.inr h')
    · show 40 * max (2 * (BitVec.ofNat 64 (g 30).toNat).toNat) 4 + 8 ≤ 2 ^ 63
      rw [hgc]
      omega
    · constructor
      · rintro ⟨x', hx', b, sz', hb, a1, a2⟩
        rw [clG, List.mem_singleton] at hx'
        subst hx'
        rw [show ((arm 3).envAt k g st.data).regions[1]? = _ from rg1] at hb
        cases hb
        simp only at a1 a2
        exact (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)
      · intro hx
        rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hx
        exact ⟨_, List.mem_singleton_self _, _, _, rg1, by simp only; omega, by simp only; omega⟩
    · have hH := H'.box _ fun _ _ _ ↦ rfl
      have hF := form_mem hA hm rgG.2 hH
      have hoff' : ∀ q, InRange (off (reg m .rcx) 24) 16 q → ¬ scratchRet st1.data Sc q := fun q hq hs ↦
        (C.wl q ⟨(reg m .rcx, 72), List.mem_singleton_self _, hsub q hq⟩).2.2.1 (C.callee_stack hsp hSc hs)
      obtain ⟨p1, p2, p3, p4, p5⟩ := H'.rawPre C hsp hSc (by show 8 ≤ 80; decide) (c := (g 30).toNat) (n := 40) (a := off (reg m .rcx) 24)
        (by unfold NoWrap; omega) (fun q hq ↦ ⟨hmine q hq, hoff' q hq⟩) hF.w3 (by rw [off_off]; exact hF.w4) fun b hb ↦ List.mem_append_left _ hb
      refine ⟨.of (by rw [hsp]; exact C.al) H'.df, hrt, by rw [hrdi]; exact p1, ?_, p2, ?_, ?_, ?_⟩
      · show 40 * (BitVec.ofNat 64 (g 30).toNat).toNat < 2 ^ 63
        rw [hgc]
        exact hc63
      · rw [hrdi]; exact p3
      · rw [hrdi]; exact p4
      · rw [hrdi]; exact p5
    · -- the memory after the leaf
      have q1 : rsOk 80 6 (arm 3) = true := by decide +kernel
      have q2 : [(0, 0, 80)].all (limOk 80 6 [1] (arm 3)) = true := by decide +kernel
      have hl := hA.leaf C q1 (lim := [(0, 0, 80)]) q2 (by decide +kernel) hm H1
      have hH : HdF h pp cap f g st1.data.dmem := hl.box _ fun _ _ _ ↦ rfl
      generalize hg' : gC σP [] [(1, 24, 30), (1, 24 + 8, 40)] ((arm 3).envAt k g st.data) d2 = g' at *
      have gk : ∀ x ∈ [60, 61, 62, 33, 53, 54, 55], g' x = g x := fun x hx ↦ by
        rw [← hg']
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have gn : ∀ x ∈ [50, 51, 56, 57, 58], g' x = gOf σP ((arm 3).envAt k g st.data) x := fun x hx ↦ by
        rw [← hg']
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hgc] at hcp hby
      have hcp : (g' 30).toNat = max (2 * (g 30).toNat) 4 := hcp
      have hsz : 40 * (g' 30).toNat < 2 ^ 63 := hsz
      have hal : (g' 40).toNat % 8 = 0 := hal
      refine ⟨hN gn, hcp, hsz, hal, (gk 60 (by decide)).trans H.cc, (gk 61 (by decide)).trans H.cp, (gk 62 (by decide)).trans H.n, (gk 33 (by decide)).trans H.len, fun l hl ↦ ?_,
        es_keep H.hd.size hH.es fun a ha ↦ hrs a ha inRegions_nil, fun e he ↦ prAt_move (hH.prs e he) fun b hb ↦ ?_⟩
      · exact (gk (53 + l) (by interval_cases l <;> decide)).trans (H.k l hl)
      · rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
        refine (hby (40 * e + b) (by omega) (fun _ hx ↦ nomatch hx) (by omega)).trans ?_
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hl.block_byte (a := g 40 + BitVec.ofNat 64 (40 * e + b))
          (inRegions_append.mpr (.inl (Push.buf_mem (inRange_base (by omega)))))).1
        rw [hv]
        rfl
  · have hne : f.prods.length ≠ (g 30).toNat := fun e ↦ nomatch (hfull hc0.1).mp e
    obtain ⟨g', hB⟩ := quiet (arm 3) app (P' := AppP h pp cap f (i - base, j - base, w * ofK v)) C hA hm hpc p1 rfl rfl (gOf_keep (by decide)) fun d H ↦
      ⟨H.congr (gOf_keep (by decide)), hN fun _ _ ↦ rfl, by
        rw [show gOf σP ((arm 3).envAt k g st.data) 30 = g 30 from rfl]
        omega⟩
    exact app_step hp C hB

end

#guard_axioms col_arm
#guard_axioms scaled_arm
#guard_axioms prod_arm

end ProverAsm.Bus.X64.LeafFns.Form
