module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Insert

/-!
# The small sort: both halves sorted

From a leaf with the first `p` entries of each half sorted in the scratch (`Two`), the first half's insertion (`ia`),
or, `h = p`, its end (`ih`); then the second half's (`ja`), or its end (`bm`). `PBm`, the facts at `bm`: both halves
sorted in the scratch. Below 8 entries `p = 1`: `s1_run`, from `s1` to `bm`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure04
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv)

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

/-- **The facts at `ih`**: the first half sorted, the second's first `p` entries. -/
def PIh (m0 : MachineData) (xs A cur B : List Ent) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Sm m0 xs A cur B g ∧ Slc m0 A cur B d.dmem ∧
    (∃ l, Run cur 0 (cur.length / 2) l ∧ Pos m0 cur d.dmem 0 l) ∧
    ∃ p q, 1 ≤ p ∧ p ≤ cur.length - cur.length / 2 ∧ Run cur (cur.length / 2) p q ∧
      Pos m0 cur d.dmem (cur.length / 2) q ∧ g 40 = BitVec.ofNat 64 p ∧
      g 41 = BitVec.ofNat 64 (cur.length - cur.length / 2)

/-- **The facts at `bm`**: both halves sorted. -/
def PBm (m0 : MachineData) (xs A cur B : List Ent) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Sm m0 xs A cur B g ∧ Slc m0 A cur B d.dmem ∧
    (∃ l, Run cur 0 (cur.length / 2) l ∧ Pos m0 cur d.dmem 0 l) ∧
    (∃ r, Run cur (cur.length / 2) (cur.length - cur.length / 2) r ∧ Pos m0 cur d.dmem (cur.length / 2) r) ∧
    g 51 = reg m0 .rdx + BitVec.ofNat 64 (32 * (cur.length / 2))

/-- **The first `p` entries of each half sorted** in the scratch. -/
def Two (m0 : MachineData) (cur : List Ent) (p : Nat) (d : DataMem) : Prop :=
  (∃ l, Run cur 0 p l ∧ Pos m0 cur d 0 l) ∧ ∃ q, Run cur (cur.length / 2) p q ∧ Pos m0 cur d (cur.length / 2) q

/-- `32 p`, by the code's 32-bit shift. -/
theorem shl5w_ofNat {p : Nat} (h : p ≤ 32) : BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 p))
    (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * p) := by
  interval_cases p <;> decide

/-- `32` or `0`, from a comparison's bit in a cleared register. -/
theorem oBit [Kraken.Labels] {E : Env} (c : SBool) :
    (shl5w (bitS c)).eval E = BitVec.ofNat 64 (32 * if c.eval E = true then 1 else 0) := by
  show BinOp.apply .shl .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if c.eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 5) = _
  cases c.eval E <;> decide

/-- **The facts at `s1`.** -/
def PS1 (m0 : MachineData) (xs A cur B : List Ent) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Sm m0 xs A cur B g ∧ Slc m0 A cur B d.dmem ∧
    g 23 = reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + cur.length / 2)) ∧
    g 24 = reg m0 .rdx + BitVec.ofNat 64 (32 * (cur.length / 2))

theorem frameCut_s1 : FrameCut s1 := ⟨rfl, fun _ hq => List.mem_singleton.mp hq⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs A cur B : List Ent} {rm : List (BitVec 64 × Nat)}
  {m0 : MachineData} {k : Nat}

/-- Weaker facts at a cut. -/
theorem at2_imp {C : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) C (Pq rt σ S m0 C Q) g st) (h : Q g st.data → Q' g st.data) :
    At2 k m0 F (Out σ S m0) (Hv m0) C (Pq rt σ S m0 C Q') g st :=
  { hA with p := ⟨hA.p.1, hA.p.2.1, hA.p.2.2.1, hA.p.2.2.2.1, hA.p.2.2.2.2.1, h hA.p.2.2.2.2.2⟩ }

/-- **A leaf into a cut with no window.** -/
theorem leaf0 (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {C D : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) C (Pq rt σ S m0 C Q) g st) (hcA : FrameCut C) (hcB : FrameCut D)
    (hrs : D.rs = rs0) (hro : D.ro = [1]) (hbd : D.bounds = []) (hbn : D.born = []) (hal : D.aliases = [])
    (hdB : (0, 0, F) ∈ D.dirty) (hm : Match (C.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + D.i))
    {σ' : List (Nat × Sym)} (hok : edgeOkF 18 σ' C D 2 Sy (writable C) = true)
    (e17 : gOf σ' (C.envAt k g st.data) 17 = g 17) (e18 : gOf σ' (C.envAt k g st.data) 18 = g 18)
    (h18 : g 18 = gotAddr "memcpy") (hQ : Q' (gOf σ' (C.envAt k g st.data)) s.data) :
    At2 k m0 F (Out σ S m0) (Hv m0) D (Pq rt σ S m0 D Q') (gOf σ' (C.envAt k g st.data)) s := by
  refine leafW hb hS hA hcA hcB hro hbd hdB (ws := []) hbn hm hpc hok ?_ (fun w hw => absurd hw List.not_mem_nil)
    List.Pairwise.nil (fun p hp => by rw [hal] at hp; cases hp) hQ
  show D.rs.map (fun p => (gOf σ' (C.envAt k g st.data) p.1, p.2)) = _
  rw [hrs]
  show [(gOf σ' (C.envAt k g st.data) 17, 152), (gOf σ' (C.envAt k g st.data) 18, 8)] = _
  rw [e17, e18, h18, Kit.base17 hA]
  rfl

/-- The second half's length, as the code computes it. -/
theorem rest_eval {E : Env} (h21 : E.vars 21 = BitVec.ofNat 64 cur.length)
    (h22 : E.vars 22 = BitVec.ofNat 64 (cur.length / 2)) :
    (sub64 lenS halfS).eval E = BitVec.ofNat 64 (cur.length - cur.length / 2) := by
  show BinOp.apply .sub .W64 (E.vars 21) (E.vars 22) = _
  rw [h21, h22, sub_ofNat (Nat.div_le_self _ _)]

/-! ## The second half -/

/-- **From `ih` to `bm`**: the second half's insertion, if any entry is left. -/
theorem ih_run (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) ih (Pq rt σ S m0 ih (PIh m0 xs A cur B)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 F (Out σ S m0) (Hv m0) bm (Pq rt σ S m0 bm (PBm m0 xs A cur B)) g' st') st := by
  obtain ⟨-, -, -, -, -, hsm, hsl, ⟨l, hl, hpl⟩, p, q, hp1, hpm, hq, hpq, e40, e41⟩ := hA.p
  have e18 := got18 hA rfl rfl
  have e3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hlen := hsm.len
  have hrm := hsm.room
  have h32 := hsm.n32
  have h2 := hsm.n2
  have hll := hl.length
  have hql := hq.length
  set E := ih.envAt k g st.data with hE
  have hcH : curH.eval E = _ := curH_eval (E := E) hsm.c hsm.h (by omega)
  have hsH : scrH.eval E = _ := scrH_eval (E := E) e3 hsm.h (by omega)
  have hcd : (ltS (.var 40) (.var 41)).eval E = decide (p < cur.length - cur.length / 2) :=
    lt_vals e40 e41 (by omega) (by omega)
  -- the leaves write only the frame
  have keep : ∀ {s : MachineState} {Sy : SState}, Match E Sy s.data → writesWithin Sy [(0, 0, F)] = true →
      Slc m0 A cur B s.data.dmem ∧ Pos m0 cur s.data.dmem 0 l ∧ Pos m0 cur s.data.dmem (cur.length / 2) q := by
    intro s Sy hm hw
    have hk := leaf_same hb hS hA frameCut_ih hm hw 0 0 0 0 0 0 fun w hw => absurd hw List.not_mem_nil
    exact ⟨hsl.keep hsm hk, hpl.keep hk (by omega) fun j _ _ => by omega, hpq.keep hk (by omega) fun j _ _ => by omega⟩
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTable code) wIh ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the second half sorted already
    obtain ⟨h1, h2', h3⟩ := keep hm wFr.2.2.2.2.1
    have hc1 : (SBool.not (ltS (.var 40) (.var 41))).eval E = true := hc.1
    rw [ev_not, hcd, Bool.not_eq_true', decide_eq_false_iff_not] at hc1
    obtain rfl : p = cur.length - cur.length / 2 := by omega
    exact .done _ ⟨_, leaf0 hb hS hA frameCut_ih frameCut_bm rfl rfl rfl rfl rfl (List.mem_singleton_self _) hm hpc
      okIhBm rfl rfl e18 ⟨hsm.ghost rfl rfl rfl, h1, ⟨l, hl, h2'⟩, ⟨q, hq, h3⟩, hsH⟩⟩
  · -- its insertion
    obtain ⟨h1, h2', h3⟩ := keep hm wFr.2.2.2.2.2
    have hc1 : (SBool.not (ltS (.var 40) (.var 41))).eval E = false := hc.1
    rw [ev_not, hcd, Bool.not_eq_false', decide_eq_true_eq] at hc1
    set g0 := gOf σJa E with hg0
    have e42 : g0 42 = BitVec.ofNat 64 p := e40
    have hsh : (shl5 (.var 40)).eval E = BitVec.ofNat 64 (32 * p) := by
      show BinOp.apply .shl .W64 (g 40) (BitVec.ofNat 64 5) = _
      rw [e40]
      exact shl5_ofNat (by omega)
    have e43 : g0 43 = BitVec.ofNat 64 (32 * p) := by
      show BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (g 40)) (BitVec.ofNat 64 5) = _
      rw [e40]
      exact shl5w_ofNat (by omega)
    have e45 : g0 45 = reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + (cur.length / 2 + p))) := by
      show (add64 curH (shl5 (.var 40))).eval E = _
      rw [ev_add64, hsh]
      exact add_c' hcH (by omega)
    have e47 : g0 47 = reg m0 .rdx + BitVec.ofNat 64 (32 * (cur.length / 2 + p - 1)) := by
      show (add64 (add64 scrH (shl5 (.var 40))) m32).eval E = _
      rw [ev_add64, ev_add64, hsh, hsH, addr_add]
      exact m32_add (by omega)
    have H : Hf m0 xs A cur B halfJ (cur.length / 2) (cur.length - cur.length / 2) 0 l g0 :=
      ⟨hsm.ghost rfl rfl rfl,
      (show g 17 = _ from Kit.base17 hA), e18, hcH, hsH, e41, by omega, .inl (by omega), by omega⟩
    refine (ins_run hp hb hS halfJ_ok H _ p rfl (to_I hb hS halfJ_ok H hA frameCut_ih hm hpc okIhJa
      ⟨⟨fun _ _ => rfl, h1, h2'⟩, hp1, hc1, ⟨e42, e43, e45, e47⟩, q, hq, h3⟩)).mono fun s' ⟨g', hX⟩ => ⟨g', ?_⟩
    refine at2_imp hX fun ⟨⟨hg, hs1, hs2⟩, r, hr, hs3⟩ => ⟨?_, hs1, ⟨l, hl, hs2⟩, ⟨r, hr, hs3⟩, ?_⟩
    · exact H.sm.ghost (hg 20 (by omega)) (hg 21 (by omega)) (hg 22 (by omega))
    · exact (hg 51 (by omega)).trans hsH

/-! ## The first half -/

/-- **From a leaf at `ih`**, the halves sorted up to `p = h`, to `bm`. -/
theorem two_ih (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {C : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) C (Pq rt σ S m0 C Q) g st) (hcA : FrameCut C)
    (e18 : g 18 = gotAddr "memcpy") (hm : Match (C.envAt k g st.data) Sy s.data)
    (hpc : s.pc = Host.addrOf (k + ih.i)) (hsm : Sm m0 xs A cur B g) (hsl : Slc m0 A cur B s.data.dmem) {p : Nat}
    (hok : edgeOkF 18 (σIh p) C ih 2 Sy (writable C) = true) (hp1 : 1 ≤ p) (hph : p = cur.length / 2)
    (h2 : Two m0 cur p s.data.dmem) : Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 F (Out σ S m0) (Hv m0) bm (Pq rt σ S m0 bm (PBm m0 xs A cur B)) g' st') s := by
  obtain ⟨⟨l, hl, hpl⟩, q, hq, hpq⟩ := h2
  refine ih_run hp hb hS (leaf0 hb hS hA hcA frameCut_ih rfl rfl rfl rfl rfl (List.mem_singleton_self _) hm hpc hok
    rfl rfl e18 ⟨hsm.ghost rfl rfl rfl, hsl, ⟨l, by rw [← hph]; exact hl, hpl⟩, p, q, hp1, by omega, hq, hpq, rfl, ?_⟩)
  exact rest_eval (E := C.envAt k g st.data) hsm.n hsm.h

/-- **From a leaf at `ia`**, the halves sorted up to `p < h`, to `bm`. -/
theorem two_ia (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {C : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) C (Pq rt σ S m0 C Q) g st) (hcA : FrameCut C)
    (e18 : g 18 = gotAddr "memcpy") (hm : Match (C.envAt k g st.data) Sy s.data)
    (hpc : s.pc = Host.addrOf (k + ia.i)) (hsm : Sm m0 xs A cur B g) (hsl : Slc m0 A cur B s.data.dmem)
    {p a b : Nat} (hok : edgeOkF 18 (σFst p a b) C ia 2 Sy (writable C) = true) (hp1 : 1 ≤ p) (ha : a = 32 * p)
    (hb' : b = 32 * (p - 1)) (hph : p < cur.length / 2) (h2 : Two m0 cur p s.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 F (Out σ S m0) (Hv m0) bm (Pq rt σ S m0 bm (PBm m0 xs A cur B)) g' st') s := by
  obtain ⟨⟨l, hl, hpl⟩, q, hq, hpq⟩ := h2
  have e3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hlen := hsm.len
  have h32 := hsm.n32
  have hql := hq.length
  have hrest := rest_eval (E := C.envAt k g st.data) hsm.n hsm.h
  have H : Hf m0 xs A cur B halfI 0 (cur.length / 2) (cur.length / 2) q (gOf (σFst p a b) (C.envAt k g st.data)) :=
    ⟨hsm.ghost rfl rfl rfl,
      (show g 17 = _ from Kit.base17 hA), e18, hsm.c, e3.trans (BitVec.add_zero _).symm, hsm.h, by omega,
      .inr (by omega), by omega⟩
  have hidx : IdxI m0 A.length 0 p (gOf (σFst p a b) (C.envAt k g st.data)) := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show BitVec.ofNat 64 a = _
      rw [ha]
    · show (add64 curS (.lit a)).eval _ = _
      rw [ev_add64]
      exact add_c' (c := a) (show curS.eval (C.envAt k g st.data) = _ from hsm.c) (by omega)
    · show (add64 (.var 3) (.lit b)).eval _ = _
      rw [ev_add64]
      show g 3 + BitVec.ofNat 64 b = _
      rw [e3, hb', Nat.zero_add]
  refine Eventually.bind (ins_run hp hb hS halfI_ok H _ p rfl (to_I hb hS halfI_ok H hA hcA hm hpc hok
    ⟨⟨fun _ _ => rfl, hsl, hpq⟩, hp1, hph, hidx, l, hl, hpl⟩)) fun s' ⟨g', hX⟩ => ih_run hp hb hS (at2_imp hX ?_)
  intro ⟨⟨hg, hs1, hs2⟩, r, hr, hs3⟩
  exact ⟨H.sm.ghost (hg 20 (by omega)) (hg 21 (by omega)) (hg 22 (by omega)), hs1, ⟨r, hr, hs3⟩, p, q, hp1, by omega,
    hq, hs2, hg 40 (by omega), (hg 41 (by omega)).trans hrest⟩

/-! ## Below 8 entries -/

/-- **From `s1` to `bm`**: each half's first entry copied, then the insertions. -/
theorem s1_run (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) s1 (Pq rt σ S m0 s1 (PS1 m0 xs A cur B)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 F (Out σ S m0) (Hv m0) bm (Pq rt σ S m0 bm (PBm m0 xs A cur B)) g' st') st := by
  obtain ⟨-, -, -, -, -, hsm, hsl, e23, e24⟩ := hA.p
  have e18 := got18 hA rfl rfl
  have e3 : g 3 = reg m0 .rdx + BitVec.ofNat 64 (32 * 0) := (hA.fixed.regs .rdx).trans (BitVec.add_zero _).symm
  have hlen := hsm.len
  have hrm := hsm.room
  have h32 := hsm.n32
  have h2 := hsm.n2
  set E := s1.envAt k g st.data with hE
  have r2 : E.regions[2]? = some (g 20, 32) := rfl
  have r3 : E.regions[3]? = some (g 23, 32) := rfl
  have r4 : E.regions[4]? = some (g 3, 32) := rfl
  have r5 : E.regions[5]? = some (g 24, 32) := rfl
  have hx0 := hsl.ent (p := 0) (by omega)
  rw [Nat.add_zero, ← hsm.c] at hx0
  have hx1 := hsl.ent (p := cur.length / 2) (by omega)
  rw [← e23] at hx1
  have hcd : (ltS (.lit 1) halfS).eval E = decide (1 < cur.length / 2) :=
    lt_vals (i := 1) (j := cur.length / 2) rfl hsm.h (by omega) (by omega)
  have put : ∀ {s : MachineState} {Sy : SState}, Match E Sy s.data → PutOk 4 0 (lds 2 0) Sy = true →
      PutOk 5 0 (lds 3 0) Sy = true → writesWithin Sy [(0, 0, F), (4, 0, 32), (5, 0, 32)] = true →
      Slc m0 A cur B s.data.dmem ∧ Two m0 cur 1 s.data.dmem := by
    intro s Sy hm p1 p2 hw
    have hk := leaf_same hb hS hA frameCut_s1 hm hw 0 0 (32 * 0) (32 * 0 + 32) (32 * (cur.length / 2))
      (32 * (cur.length / 2) + 32) fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact lim_s (o := 32 * 0) (sz := 32) (by show some (g 3, 32) = _; rw [e3]) (by omega) (.inl (by omega))
        · exact lim_s (o := 32 * (cur.length / 2)) (sz := 32) (by show some (g 24, 32) = _; rw [e24]) (by omega)
            (.inr (by omega))
    have h1 := ent_put hm r4 (by omega) p1 (lds_eval r2 (at0 hx0)) (entW hx0)
    rw [add_c' (b := 32 * (0 + 0)) e3 (by omega)] at h1
    have h2 := ent_put hm r5 (by omega) p2 (lds_eval r3 (at0 hx1)) (entW hx1)
    rw [add_c' (b := 32 * (cur.length / 2 + 0)) e24 (by omega)] at h2
    exact ⟨hsl.keep hsm hk, ⟨[0], run_one _ _, (pos_nil 0).snoc h1⟩, [cur.length / 2], run_one _ _,
      (pos_nil _).snoc h2⟩
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := wS1_put
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTable code) wS1 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hc1 : (SBool.not (ltS (.lit 1) halfS)).eval E = true := hc.1
    rw [ev_not, hcd, Bool.not_eq_true', decide_eq_false_iff_not] at hc1
    obtain ⟨h1, h3⟩ := put hm p1 p2 p3
    exact two_ih hp hb hS hA frameCut_s1 e18 hm hpc hsm h1 okS1Ih (Nat.le_refl 1) (by omega) h3
  · have hc1 : (SBool.not (ltS (.lit 1) halfS)).eval E = false := hc.1
    rw [ev_not, hcd, Bool.not_eq_false', decide_eq_true_eq] at hc1
    obtain ⟨h1, h3⟩ := put hm p4 p5 p6
    exact two_ia hp hb hS hA frameCut_s1 e18 hm hpc hsm h1 okS1Ia (Nat.le_refl 1) rfl rfl hc1 h3

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs
