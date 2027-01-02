module

public import ProverAsm.Bus.X64.LeafFns.Form.Start
import all ProverAsm.Bus.X64.LeafFns.Form.Cuts
import ProverAsm.Contract.Prove.ImageTransform
import ProverAsm.Heavy

/-!
# `leaf::accumulate_form`: the return, an edge, and the arms of `Const`, `Col` and `Scaled`

- `form_mem`: the form in memory after a leaf that kept its words;
- `fin`: the return;
- `quiet`: an edge that writes nothing;
- `const_arm`; `coef_arm`: the two arms that add to a coefficient, whose bounds check holds.
-/

namespace ProverAsm.Bus.X64.LeafFns.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage (inRange_base)
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LeafFns.Mul
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks vblk leafWord inRegions_nil inRegions_append)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq sub_eq mul_eq load_usize)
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

/-- **The form in memory** after a leaf that kept its words. -/
theorem form_mem {i ret : Nat} {op : List (Nat × Nat)} {rg : List (Reg64 × Sym)} {ws : List Write} {P : (Nat → BitVec 64) → DataMem → Prop} {bl : (Nat → BitVec 64) → List Blk}
    (hA : AtO (pa rt S σ m gv r0) k 6 [1] (mk t i ret op rg ws) bl P g st) (hm : Match ((mk t i ret op rg ws).envAt k g st.data) Sy st1.data)
    (hel : el (mk t i ret op rg ws) Sy 1 0 fg = true) (H : HdF h pp0 cap0 f g st1.data.dmem) : FormAt st1.data.dmem (reg m .rcx) h (g 40) (g 30).toNat f := by
  have hb := (regs_at hA).2.1
  simp only [el, fg, List.mapIdx_cons, List.mapIdx_nil, List.all_cons, List.all_nil, Bool.and_eq_true] at hel
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hel
  have hn : f.prods.length < 2 ^ 64 := by have := H.buf.le; have := (g 30).isLt; omega
  have u0 := leafWord (A := mk t i ret op rg ws) (st := st) hm w0 hb
  have u1 := leafWord (A := mk t i ret op rg ws) (st := st) hm w1 hb
  have u2 := leafWord (A := mk t i ret op rg ws) (st := st) hm w2 hb
  have u3 := leafWord (A := mk t i ret op rg ws) (st := st) hm w3 hb
  have u4 := leafWord (A := mk t i ret op rg ws) (st := st) hm w4 hb
  have u5 := leafWord (A := mk t i ret op rg ws) (st := st) hm w5 hb
  have v0 : UsizeAt st1.data.dmem (off (reg m .rcx) 0) (g 60).toNat := u0
  have v1 : UsizeAt st1.data.dmem (off (reg m .rcx) 8) (g 61).toNat := u1
  have v2 : UsizeAt st1.data.dmem (off (reg m .rcx) 16) (g 62).toNat := u2
  have v5 : UsizeAt st1.data.dmem (off (reg m .rcx) 40) (g 33).toNat := u5
  rw [H.cc, ofNat_toNat_lt (by have := H.hd.lt; omega), show off (reg m .rcx) 0 = reg m .rcx from BitVec.add_zero _] at v0
  rw [H.cp] at v1
  rw [H.n, ofNat_toNat_lt (by have := H.hd.lt; have := H.hd.le; omega)] at v2
  rw [H.len, ofNat_toNat_lt hn] at v5
  refine ⟨H.hd, H.buf, v0, v1, v2, u3, u4, v5, usize_e fun l hl ↦ ?_, H.es, H.prs⟩
  have e : UsizeAt st1.data.dmem (off (reg m .rcx) (48 + 8 * l)) (g (53 + l)).toNat := by
    interval_cases l
    · exact leafWord (A := mk t i ret op rg ws) (st := st) hm w6 hb
    · exact leafWord (A := mk t i ret op rg ws) (st := st) hm w7 hb
    · exact leafWord (A := mk t i ret op rg ws) (st := st) hm w8 hb
  rw [H.k l hl, ofNat_toNat_lt (limbW_lt _ _)] at e
  rwa [off_off]

/-! ## The return -/

theorem fin_leaf (C : (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0).Ok)
    (hA : AtO (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] (done t) (blF h) (HdF h pp cap f) g st)
    (hm : Match ((done t).envAt k g st.data) Sy st1.data) (hpc : st1.pc = Int64.ofBitVec ((Sym.var 16).eval ((done t).envAt k g st.data)))
    (hck : ckR t Sy = true) : Done Stp rt S σ m h pp cap f st1 := by
  simp only [ckR, Bool.and_eq_true] at hck
  obtain ⟨a1, a2, σ2, E, H⟩ := AtO.ret C hA hm hpc hck.1
  have hH : HdF h pp cap f g st1.data.dmem := H.box _ fun _ _ _ ↦ rfl
  exact .inl ⟨a1, a2, σ2, _, E, _, _, rfl, form_mem hA hm hck.2 hH, hH.same⟩

/-- **The return.** -/
theorem fin (hp : Placed code k) (C : (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0).Ok) (ht : Tg t)
    (hA : AtO (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] (done t) (blF h) (HdF h pp cap f) g st) :
    Eventually (step1 Host.exe) (Done Stp rt S σ m h pp cap f) st := by
  have hk := ckD
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k6⟩ := hk
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact At2.walk hp hA (cuts := []) (jt := J) wD0 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (fin_leaf C hA hm hpc k0), trivial⟩
  · exact At2.walk hp hA (cuts := []) (jt := J) wD1 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (fin_leaf C hA hm hpc k1), trivial⟩
  · exact At2.walk hp hA (cuts := []) (jt := J) wD2 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (fin_leaf C hA hm hpc k2), trivial⟩
  · exact At2.walk hp hA (cuts := []) (jt := J) wD3 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (fin_leaf C hA hm hpc k3), trivial⟩
  · exact At2.walk hp hA (cuts := []) (jt := J) wD6 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (fin_leaf C hA hm hpc k6), trivial⟩

/-! ## Edges -/

/-- The ghosts that an edge keeps. -/
theorem gOf_keep {σs : List (Nat × Sym)} {A : Cut2} {d : MachineData} {l : List Nat} (hl : l.all (fun j ↦ (σs.lookup j).isNone) = true) :
    ∀ j ∈ l, gOf σs (A.envAt k g d) j = g j := fun j hj ↦ by
  have := List.all_eq_true.mp hl j hj
  unfold gOf sv
  rw [Option.isNone_iff_eq_none.mp this]
  rfl

/-- **An edge between cuts with no open range**, the blocks the same. -/
theorem quiet (A B : Cut2) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} {P P' : (Nat → BitVec 64) → DataMem → Prop} (C : (pa rt S σ m gv r0).Ok)
    (hA : AtO (pa rt S σ m gv r0) k 6 [1] A (blF h) P g st) (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hck : eg A B σs Sy lim = true) (hbA : blks 6 A g = []) (hbB : blks 6 B (gOf σs (A.envAt k g st.data)) = [])
    (hg : ∀ j ∈ [30, 40], gOf σs (A.envAt k g st.data) j = g j) (hP : ∀ d, P g d → P' (gOf σs (A.envAt k g st.data)) d) :
    ∃ g', AtO (pa rt S σ m gv r0) k 6 [1] B (blF h) P' g' st1 := by
  simp only [eg, Bool.and_eq_true] at hck
  have hb : blF h (gOf σs (A.envAt k g st.data)) = blF h g := blF_congr (hg 30 (by decide)) (hg 40 (by decide))
  refine ⟨_, AtO.edge (bl' := blF h) (P' := P') C hA hm hpc hck.1 hck.2 fun σ' H ↦ ?_⟩
  rw [hbB, hb]
  rw [hbA] at H
  exact H.move .rfl opIn_nil fun d hd ↦ hP d (H.box d hd)

/-- What holds at a cut with no open range. -/
theorem now {A : Cut2} {bl : (Nat → BitVec 64) → List Blk} {P : (Nat → BitVec 64) → DataMem → Prop} {z : Pm}
    (hA : AtO z k 6 [1] A bl P g st) : P g st.data.dmem := by
  obtain ⟨-, σ1, H⟩ := hA.p
  exact H.box _ fun _ _ _ ↦ rfl

/-! ## `Const` -/

theorem const_arm {v : K} (F : Fy (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) inputs) (hw : BytesAt m.dmem (reg m .rsi) w.toBytes) (hp : Placed code k)
    (hc : Balance.CoordAt st.data.dmem (reg m .rdi) (.const v)) (hA : AtO (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] (arm 0) (blF h) (HdF h pp cap f) g st) :
    Eventually (step1 Host.exe) (Done Stp rt S σ m h pp cap { f with constant := f.constant + w * ofK v }) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := J) w0 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have b3 : ((arm 0).envAt k g st.data).base 3 = reg m .rdi := Env.base_eq (regs_at hA).2.2.2
  have b2 : ((arm 0).envAt k g st.data).base 2 = reg m .rsi := Env.base_eq (regs_at hA).2.2.1
  have hx := load_K (env := (arm 0).envAt k g st.data) b3 hc.2
  obtain ⟨-, σ1, H1⟩ := hA.p
  have hl := w_loads F hw H1 (env := (arm 0).envAt k g st.data) rfl b2
  obtain ⟨g', hB⟩ := quiet (arm 0) (done 0) (P' := HdF h pp cap { f with constant := f.constant + w * ofK v }) F.ok hA hm hpc ckK rfl rfl (gOf_keep (by decide)) fun d H ↦ by
    have hk := eval_mulLk (ws := wS) (ks := fun l ↦ .var (53 + l)) (env := (arm 0).envAt k g st.data) hl hx H.k
    exact { hd := ⟨H.hd.size, H.hd.le, H.hd.lt, H.hd.ne, H.hd.al, H.hd.nw⟩, buf := H.buf, cc := H.cc, cp := H.cp, n := H.n, len := H.len, es := H.es, prs := H.prs, same := H.same,
            k := fun l hl ↦ by
              interval_cases l
              · exact hk 0 (by decide)
              · exact hk 1 (by decide)
              · exact hk 2 (by decide) }
  exact fin hp F.ok (.inl rfl) hB

/-! ## `Col` and `Scaled` -/

/-- A coefficient's index, loaded. -/
theorem ix_eval {env : Env} {o i : Nat} (hl : (Sym.load 3 o 8).eval env = BitVec.ofNat 64 i) (h3 : env.vars 3 = BitVec.ofNat 64 base) (hb : base ≤ i) (hi : i < 2 ^ 64) :
    (Sym.bin .sub .W64 (.load 3 o 8) (.var Reg64.rdx.idx)).eval env = BitVec.ofNat 64 (i - base) := by
  show BinOp.apply .sub .W64 ((Sym.load 3 o 8).eval env) (env.vars 3) = _
  rw [sub_eq, hl, h3]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : i - base < 2 ^ 64)]
  omega

/-- A place in a buffer of elements of `8 * (1 + s)` bytes, as the code computes it. -/
theorem place_eval {env : Env} {b : BitVec 64} {x bs : Sym} {i s : Nat} (hx : x.eval env = BitVec.ofNat 64 i) (hbs : bs.eval env = b) :
    (Sym.bin .add .W64 bs (.bin .mul .W64 (.bin .add .W64 x (.bin .mul .W64 x (.lit s))) (.lit 8))).eval env = off b ((1 + s) * 8 * i) := by
  show BinOp.apply .add .W64 (bs.eval env) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (x.eval env) (BinOp.apply .mul .W64 (x.eval env) (BitVec.ofNat 64 s))) (BitVec.ofNat 64 8)) = _
  rw [add_eq, mul_eq, add_eq, mul_eq, hx, hbs, off, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 2
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_comm i s, Nat.mul_right_comm s 8 i, Nat.mul_comm 8 i]

/-- The bounds check. -/
theorem bound_eval {env : Env} {i n : Nat} {b : Bool} (hx : ix.eval env = BitVec.ofNat 64 i) (hn : env.vars 62 = BitVec.ofNat 64 n) (hi : i < n) (hn64 : n < 2 ^ 64)
    (hc : (SBool.not (.cmp .ult .W64 ix (.var 62))).eval env = b) : b = false := by
  rw [← hc]
  show (!(CmpOp.apply .ult .W64 (ix.eval env) (env.vars 62))) = false
  rw [hx, hn]
  simp only [CmpOp.apply, low_W64, Bool.not_eq_false']
  rw [BitVec.ult_eq_decide, decide_eq_true_eq]
  show (BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 n).toNat
  rw [ofNat_toNat_lt (by omega), ofNat_toNat_lt hn64]
  exact hi

/-- **The coefficients with number `i` another**, in a memory `d'` that has its words and keeps the others. -/
theorem es_set {d d' : DataMem} {cs cs' : Array E} {cp : BitVec 64} {i : Nat} {x : E} (hE : Es d cp cs) (hs : cs'.size = cs.size)
    (hne : ∀ j (h1 : j < cs.size) (h2 : j < cs'.size), j ≠ i → cs'[j] = cs[j]) (heq : ∀ h2 : i < cs'.size, cs'[i] = x)
    (hx : BytesAt d' (off cp (24 * i)) x.toBytes) (hk : ∀ j < cs.size, j ≠ i → ∀ b < 24, d'.get? (cp + BitVec.ofNat 64 (24 * j + b)) = d.get? (cp + BitVec.ofNat 64 (24 * j + b))) :
    Es d' cp cs' := fun j hj ↦ by
  by_cases e : j = i
  · subst e
    rw [heq hj]
    exact hx
  · rw [hne j (by omega) hj e]
    intro b hb
    have hb' : b < 24 := by rw [Push.eBytes_length] at hb; exact hb
    have := hE j (by omega) b hb
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at this ⊢
    rw [hk j (by omega) e b hb']
    exact this

/-- The arm of `Col` or `Scaled`, its coefficient open. -/
theorem coef_open {i : Nat} (ht : t = 1 ∨ t = 2) (C : (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0).Ok) (hi : i < h.n)
    (hx : ix.eval ((arm t).envAt k g st.data) = BitVec.ofNat 64 i) (hA : AtO (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] (arm t) (blF h) (HdF h pp cap f) g st) :
    ∃ g1, (∀ j, j ≠ 42 → g1 j = g j) ∧ (armA t).regions g1 = (arm t).regions g ++ [(off h.cp (24 * i), 24)] ∧
      AtO (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] (armA t) (blF h) (fun _ _ ↦ True) g1 st := by
  have H := now hA
  have hpl : pl.eval ((arm t).envAt k g st.data) = off h.cp (24 * i) := (place_eval (s := 2) (bs := .var 61) hx H.cp).trans (by rw [show (1 + 2) * 8 * i = 24 * i by omega])
  have hk := ckO
  simp only [eg, Bool.and_eq_true] at hk
  have hO : edgeOk2 σO (arm t) (armO t) 6 (arm t).S [] = true ∧ edgeCk 80 6 [1] (arm t) (armO t) σO 6 [] = true := by
    rcases ht with rfl | rfl
    · exact hk.1
    · exact hk.2
  have hg : gOf σO ((arm t).envAt k g st.data) 42 = off h.cp (24 * i) := hpl
  have hne : ∀ j, j ≠ 42 → gOf σO ((arm t).envAt k g st.data) j = g j := fun j hj ↦ by
    unfold gOf sv σO
    rw [List.lookup_cons, show (j == 42) = false from by simpa using hj]
    rfl
  have hr : (armO t).regions (gOf σO ((arm t).envAt k g st.data)) = (arm t).regions g ++ [(off h.cp (24 * i), 24)] := by
    have e : ∀ r : Reg64, gOf σO ((arm t).envAt k g st.data) r.idx = g r.idx := fun r ↦ hne _ (by cases r <;> decide)
    show [(gOf σO ((arm t).envAt k g st.data) 17, 88), (gOf σO ((arm t).envAt k g st.data) Reg64.rcx.idx, 72), (gOf σO ((arm t).envAt k g st.data) Reg64.rsi.idx, 24),
      (gOf σO ((arm t).envAt k g st.data) Reg64.rdi.idx, sz t), (gOf σO ((arm t).envAt k g st.data) 18, 28), (gOf σO ((arm t).envAt k g st.data) 19, 16),
      (gOf σO ((arm t).envAt k g st.data) 42, 24)] = _
    rw [hne 17 (by decide), hne 18 (by decide), hne 19 (by decide), e, e, e, hg]
    rfl
  have hB := AtO.edge (B := armO t) (σs := σO) (bl' := blF h) (P' := fun _ _ ↦ True) C hA hA.m hA.pc hO.1 hO.2 fun σ' H' ↦ by
    rw [show blks 6 (armO t) (gOf σO ((arm t).envAt k g st.data)) = [(off h.cp (24 * i), 24)] from by
      unfold blks; rw [hr]; rfl, blF_congr (hne 30 (by decide)) (hne 40 (by decide))]
    have hmem : (h.cp, 24 * h.n) ∈ blF h g := List.mem_append_right _ (by rw [vblk_pos (by omega)]; exact List.mem_singleton_self _)
    exact H'.move .rfl (part_open (b := (h.cp, 24 * h.n)) (o := 24 * i) (n := 24) H' (by decide) (by show 24 * i + 24 ≤ 24 * h.n; omega) hmem).1 fun _ _ ↦ trivial
  refine ⟨_, hne, hr, AtO.ali hB [(pl, 6, 0)] fun q hq ↦ ?_⟩
  obtain rfl := List.mem_singleton.mp hq
  have b6 : ((armO t).envAt k (gOf σO ((arm t).envAt k g st.data)) st.data).base 6 = off h.cp (24 * i) :=
    Env.base_eq (n := 24) (show ((armO t).regions _)[6]? = _ by rw [hr]; rfl)
  have hx' : ix.eval ((armO t).envAt k (gOf σO ((arm t).envAt k g st.data)) st.data) = BitVec.ofNat 64 i := by
    rw [← hx]
    show BinOp.apply .sub .W64 (Env.load _ 3 8 8) (gOf σO ((arm t).envAt k g st.data) 3) = BinOp.apply .sub .W64 (Env.load _ 3 8 8) (g 3)
    rw [hne 3 (by decide)]
    congr 1
  have e1 := place_eval (s := 2) (bs := .var 61) (b := h.cp) hx' ((hne 61 (by decide)).trans H.cp)
  rw [show (1 + 2) * 8 * i = 24 * i by omega] at e1
  refine e1.trans ?_
  show _ = Env.base _ 6 + BitVec.ofInt 64 0
  rw [b6]
  exact (BitVec.add_zero _).symm

/-- **The coefficient written.** -/
theorem coef_close {i : Nat} {g1 : Nat → BitVec 64} {x : E} {cs : Nat → Sym} {f' : BusForm} (ht : Tg t)
    (hp : Placed code k) (C : (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0).Ok) (hi : i < h.n)
    (hA : AtO (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] (arm t) (blF h) (HdF h pp cap f) g st) (hne : ∀ j, j ≠ 42 → g1 j = g j)
    (hr : (armA t).regions g1 = (arm t).regions g ++ [(off h.cp (24 * i), 24)])
    (hB : AtO (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] (armA t) (blF h) (fun _ _ ↦ True) g1 st)
    (hm : Match ((armA t).envAt k g1 st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + 168)) (hck : eg (armA t) (done t) [] Sy [(6, 0, 24)] = true)
    (hwr : wr Sy 6 (lm3 0 cs) = true) (hx : ∀ l < 3, (cs l).eval ((armA t).envAt k g1 st.data) = BitVec.ofNat 64 (limbW x l))
    (hf : f'.prods = f.prods ∧ f'.constant = f.constant ∧ f'.coeffs.size = f.coeffs.size)
    (hj : ∀ j (h1 : j < f.coeffs.size) (h2 : j < f'.coeffs.size), j ≠ i → f'.coeffs[j] = f.coeffs[j]) (he : ∀ h2 : i < f'.coeffs.size, f'.coeffs[i] = x) :
    Eventually (step1 Host.exe) (Done Stp rt S σ m h pp cap f') st1 := by
  have H := now hA
  simp only [eg, Bool.and_eq_true] at hck
  have r6 : ((armA t).regions g1)[6]? = some (off h.cp (24 * i), 24) := by rw [hr]; rfl
  have hlm : ∀ l < 3, UsizeAt st1.data.dmem (off (off h.cp (24 * i)) (8 * l)) (limbW x l) := fun l hl ↦ by
    have := wrote hm (env := (armA t).envAt k g1 st.data) r6 hwr (o := 0 + 8 * l) (v := cs l) (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩) (by omega)
    rwa [hx l hl, ofNat_toNat_lt (limbW_lt _ _), Nat.zero_add] at this
  have hxb := usize_e hlm
  have hb : blks 6 (armA t) g1 = [(off h.cp (24 * i), 24)] := by unfold blks; rw [hr]; rfl
  have hmem : (h.cp, 24 * h.n) ∈ blF h g1 := List.mem_append_right _ (by rw [vblk_pos (by omega)]; exact List.mem_singleton_self _)
  have hout := hm.sameOutside_within hB.wf (show writesWithin Sy [(6, 0, 24)] = true from by
    have := hck.1
    simp only [edgeOk2, Bool.and_eq_true] at this
    exact this.1.1.2)
  have hlim : ∀ a, InLim ((armA t).envAt k g1 st.data) [(6, 0, 24)] a → InRegions [(off h.cp (24 * i), 24)] a := fun a ⟨q, hq, b, sz', hbb, h1, h2⟩ ↦ by
    obtain rfl := List.mem_singleton.mp hq
    have hbb : ((armA t).regions g1)[6]? = some (b, sz') := hbb
    rw [r6] at hbb
    cases hbb
    exact ⟨_, List.mem_singleton_self _, (NativeRustcX64.Sym.inRange_iff (hB.wf.noWrap 6 _ _ r6)).mpr (by simp only at h1 h2; omega)⟩
  refine fin hp C ht (AtO.edge (B := done t) (σs := []) (bl' := blF h) (P' := HdF h pp cap f') C hB hm hpc hck.1 hck.2 fun σ' H' ↦ ?_)
  show HeldO _ (blF h g1) [] _ σ' _
  rw [hb] at H'
  have hpo := part_open (b := (h.cp, 24 * h.n)) (o := 24 * i) (n := 24) H' (by decide) (by show 24 * i + 24 ≤ 24 * h.n; omega) hmem
  refine H'.move .rfl opIn_nil fun d hd ↦ ?_
  have hd : ∀ a, InRegions (blF h g1) a → d.get? a = st1.data.dmem.get? a := fun a ha ↦ hd a ha inRegions_nil
  have hcb : ∀ {o}, o < 24 * h.n → InRegions (blF h g1) (h.cp + BitVec.ofNat 64 o) := fun ho ↦ ⟨_, hmem, inRange_base ho⟩
  have hbl : blF h g1 = blF h g := blF_congr (hne 30 (by decide)) (hne 40 (by decide))
  have H1 : HdF h pp cap f g1 st.data.dmem := H.congr fun j hj ↦ hne j (by rintro rfl; revert hj; decide)
  have hsz := H.hd.size
  have hes : Es d h.cp f'.coeffs := es_set (x := x) H.es hf.2.2 hj he (fun b hb ↦ by
      have hb' : b < 24 := by rw [Push.eBytes_length] at hb; exact hb
      refine Eq.trans ?_ (hxb b hb)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hd _ (hcb (by omega))) fun j hj' hji b hb ↦ by
    refine (hd _ (hcb (by omega))).trans (hout _ fun hl ↦ hpo.2.1 (24 * j + b) (by show _ < 24 * h.n; omega) (by omega) (hlim _ hl))
  have hps : Prs d (g1 40) f'.prods := by
    rw [hf.1]
    refine prs_keep H1.buf.le H1.prs fun a ha ↦ (hd a (inRegions_append.mpr (.inl ha))).trans (hout _ fun hl ↦ ?_)
    exact lists_apart H' ha (by rw [vblk_pos (by omega)]; exact ⟨_, List.mem_singleton_self _, hpo.2.2 a (hlim a hl)⟩)
  show HdF h pp cap f' g1 d
  exact { hd := ⟨hf.2.2.trans hsz, H.hd.le, H.hd.lt, H.hd.ne, H.hd.al, H.hd.nw⟩, buf := by rw [hf.1]; exact H1.buf, cc := H1.cc, cp := H1.cp, n := H1.n, len := by rw [hf.1]; exact H1.len,
          k := by rw [hf.2.1]; exact H1.k, es := hes, prs := hps, same := H1.same }

end

#guard_axioms fin
#guard_axioms const_arm
#guard_axioms coef_open
#guard_axioms coef_close

end ProverAsm.Bus.X64.LeafFns.Form
