module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.CutsP
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Kit.Window

/-!
# `quicksort`'s partitions: leaves into cuts with windows

A window is a range of the slice or of the scratch (`Kit.InVS`), a born region. `leafW`: a leaf into a
cut whose regions past the frame and the GOT slot are windows, pairwise apart. `vs_kept`: a leaf that
writes the frame and one window keeps every other byte of the slice and the scratch.

Addresses are offsets: `Vo m0 o` the slice's byte `o`, `To m0 o` the scratch's (`InVS`, `Apart` and
`InRange` of them by arithmetic on the offsets).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv RegsOk BornApart RegionOk InVS Within)

set_option Elab.async false

@[expose] public section

/-- The slice's byte `o`. -/
abbrev Vo (m0 : MachineData) (o : Nat) : BitVec 64 := reg m0 .rdi + BitVec.ofNat 64 o

/-- The scratch's byte `o`. -/
abbrev To (m0 : MachineData) (o : Nat) : BitVec 64 := reg m0 .rdx + BitVec.ofNat 64 o

/-- The scratch's length. -/
abbrev Kn (m0 : MachineData) : Nat := (reg m0 .rcx).toNat

/-! ## Entries -/

/-- One entry, as a list. -/
theorem elems_one {d : DataMem} {a : BitVec 64} {z : Ent} (h : EntAt d a z) : ElemsAt EntAt 32 d a [z] :=
  fun i hi => by
    obtain rfl : i = 0 := by simpa using hi
    have e : off a (32 * 0) = a := by simp [off]
    rw [e]
    exact h

/-- Entry `i`. -/
theorem elems_get {d : DataMem} {v : BitVec 64} {o : Nat} {xs : List Ent}
    (h : ElemsAt EntAt 32 d (v + BitVec.ofNat 64 o) xs) {i : Nat} (hi : i < xs.length) :
    EntAt d (v + BitVec.ofNat 64 (o + 32 * i)) xs[i] := by
  have := h i hi
  rwa [off, addr_add] at this

/-- Entries side by side, by their offset. -/
theorem elems_app {d : DataMem} {v : BitVec 64} {o o' : Nat} {l r : List Ent}
    (hl : ElemsAt EntAt 32 d (v + BitVec.ofNat 64 o) l) (hr : ElemsAt EntAt 32 d (v + BitVec.ofNat 64 o') r)
    (e : o' = o + 32 * l.length) : ElemsAt EntAt 32 d (v + BitVec.ofNat 64 o) (l ++ r) := by
  subst e
  exact Kit.elems_append hl (by rw [off, addr_add]; exact hr)

/-- Entries apart, by their offset. -/
theorem elems_sep {d : DataMem} {v : BitVec 64} {o : Nat} {l r : List Ent}
    (h : ElemsAt EntAt 32 d (v + BitVec.ofNat 64 o) (l ++ r)) :
    ElemsAt EntAt 32 d (v + BitVec.ofNat 64 o) l ∧
      ElemsAt EntAt 32 d (v + BitVec.ofNat 64 (o + 32 * l.length)) r := by
  have := Kit.elems_split h
  rwa [off, addr_add] at this

/-- An offset `0`. -/
theorem at_zero (v : BitVec 64) : v + BitVec.ofNat 64 0 = v := BitVec.add_zero v

theorem vo0 (m0 : MachineData) : Vo m0 0 = reg m0 .rdi := at_zero _
theorem to0 (m0 : MachineData) : To m0 0 = reg m0 .rdx := at_zero _

/-- Entries kept with their bytes. -/
theorem elems_keep {d d' : DataMem} {v : BitVec 64} {o : Nat} {xs : List Ent}
    (h : ElemsAt EntAt 32 d (v + BitVec.ofNat 64 o) xs)
    (hk : ∀ j, o ≤ j → j < o + 32 * xs.length →
      d'.get? (v + BitVec.ofNat 64 j) = d.get? (v + BitVec.ofNat 64 j)) :
    ElemsAt EntAt 32 d' (v + BitVec.ofNat 64 o) xs :=
  ElemsAt.of_eq entAt_local h fun i hi => by rw [addr_add]; exact hk _ (by omega) (by omega)

/-- **An entry a leaf copied**: the 32 bytes at byte `q` of region `r` from region `r'`'s. -/
theorem ent_leaf [Kraken.Labels] {E : Env} {Sy : SState} {m : MachineData} (hm : Match E Sy m) {r r' q n : Nat}
    {b b' : BitVec 64} (hb : E.regions[r]? = some (b, n)) (hq : q + 32 ≤ n)
    (hb' : E.regions[r']? = some (b', 32)) (hw : EntFrom r q r' Sy = true) {e : Ent}
    (he : EntAt E.mem0 b' e) : EntAt m.dmem (b + BitVec.ofNat 64 q) e := by
  have hW := (entAt_iff.mp he).2
  have word : ∀ o ∈ [0, 8, 16, 24], ∀ x : Nat, x < 2 ^ 64 → UsizeAt E.mem0 (b' + BitVec.ofNat 64 o) x →
      UsizeAt m.dmem (b + BitVec.ofNat 64 (q + o)) x := by
    intro o ho x hx h
    have u := ProverAsm.Bus.X64.Coarsen.usize_leaf (off := q + o) (v := .load r' o 8) hm hb
      (by simp at ho; omega) fun t ht =>
        beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hw o ho) t (List.mem_range.mpr ht))
    rwa [show (Sym.load r' o 8).eval E = E.load r' o 8 from rfl, ProverAsm.Bus.X64.Coarsen.load_usize hb' h,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at u
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := word 0 (by simp) _ hW.1 (by rw [show b' + BitVec.ofNat 64 0 = b' from BitVec.add_zero b']; exact he.1)
    rwa [Nat.add_zero] at this
  · rw [off, addr_add]; exact word 8 (by simp) _ hW.2.1 he.2.1
  · rw [off, addr_add]; exact word 16 (by simp) _ hW.2.2.1 he.2.2.1
  · rw [off, addr_add]; exact word 24 (by simp) _ hW.2.2.2 he.2.2.2

/-! ## Addresses -/

theorem frameCut_q (i : Nat) (regs : List (Reg64 × Sym)) (w : List Write) (rs : List (Nat × Nat))
    (al : List (Sym × Nat × Int)) (bd : List (Sym × Nat)) (ret : Nat) :
    Kit.FrameCut F (qcut i regs w rs al bd ret) := ⟨rfl, fun _ hq => List.mem_singleton.mp hq⟩

theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at h ⊢
  omega


section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List Ent}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData} {k : Nat}

theorem v_toNat (hb : Base rt S σ xs rm m0) {o : Nat} (h : o ≤ 32 * xs.length) :
    (Vo m0 o).toNat = (reg m0 .rdi).toNat + o := by
  have := hb.v_end
  exact toNat_add_ofNat _ _ (by omega)

theorem t_wrap (hb : Base rt S σ xs rm m0) : (reg m0 .rdx).toNat + 32 * Kn m0 ≤ 2 ^ 64 := hb.s_region.1.1

theorem t_toNat (hb : Base rt S σ xs rm m0) {o : Nat} (h : o < 32 * Kn m0) :
    (To m0 o).toNat = (reg m0 .rdx).toNat + o := by
  have := t_wrap hb
  exact toNat_add_ofNat _ _ (by omega)

theorem vt_apart (hb : Base rt S σ xs rm m0) :
    Apart (reg m0 .rdi) (32 * xs.length) (reg m0 .rdx) (32 * Kn m0) :=
  List.rel_of_pairwise_cons hb.regions.2 (List.mem_cons_self ..)

/-- A window of the slice. -/
theorem v_win (hb : Base rt S σ xs rm m0) {o n : Nat} (h : o + n ≤ 32 * xs.length) :
    InVS m0 xs (Vo m0 o, n) := by
  refine .inl ?_
  unfold Within
  simp only
  rw [v_toNat hb (by omega)]
  omega

/-- A window of the scratch. -/
theorem t_win (hb : Base rt S σ xs rm m0) {o n : Nat} (hn : 0 < n) (h : o + n ≤ 32 * Kn m0) :
    InVS m0 xs (To m0 o, n) := by
  have hK : Kn m0 = (reg m0 .rcx).toNat := rfl
  refine .inr ?_
  unfold Within
  simp only
  rw [t_toNat hb (by omega)]
  omega

theorem v_vs (hb : Base rt S σ xs rm m0) {o : Nat} (h : o < 32 * xs.length) : Kit.VS m0 (Vo m0 o) := by
  have := hb.v_end
  refine .inl ?_
  rw [inRange_iff (by rw [hb.2.2.1]; omega), v_toNat hb (by omega), hb.2.2.1]
  omega

theorem t_vs (hb : Base rt S σ xs rm m0) {o : Nat} (h : o < 32 * Kn m0) : Kit.VS m0 (To m0 o) := by
  have := t_wrap hb
  refine .inr ?_
  rw [inRange_iff this, t_toNat hb h]
  omega

theorem vv_apart (hb : Base rt S σ xs rm m0) {a n b n' : Nat} (h : a + n ≤ b ∨ b + n' ≤ a)
    (ha : a + n ≤ 32 * xs.length) (hb' : b + n' ≤ 32 * xs.length) : Apart (Vo m0 a) n (Vo m0 b) n' := by
  unfold Apart
  rw [v_toNat hb (by omega), v_toNat hb (by omega)]
  omega

theorem tt_apart (hb : Base rt S σ xs rm m0) {a n b n' : Nat} (h : a + n ≤ b ∨ b + n' ≤ a) (hn : 0 < n)
    (hn' : 0 < n') (ha : a + n ≤ 32 * Kn m0) (hb' : b + n' ≤ 32 * Kn m0) :
    Apart (To m0 a) n (To m0 b) n' := by
  unfold Apart
  rw [t_toNat hb (by omega), t_toNat hb (by omega)]
  omega

theorem vt_disj (hb : Base rt S σ xs rm m0) {a n b n' : Nat} (hn' : 0 < n')
    (ha : a + n ≤ 32 * xs.length) (hb' : b + n' ≤ 32 * Kn m0) : Apart (Vo m0 a) n (To m0 b) n' := by
  have := vt_apart hb
  unfold Apart at this ⊢
  rw [v_toNat hb (by omega), t_toNat hb (by omega)]
  omega

/-- A byte of the slice in a window of it. -/
theorem v_in (hb : Base rt S σ xs rm m0) {a n o : Nat} (ha : a + n ≤ 32 * xs.length)
    (ho : o < 32 * xs.length) (h : InRange (Vo m0 a) n (Vo m0 o)) : a ≤ o ∧ o < a + n := by
  have := hb.v_end
  rw [inRange_iff (by rw [v_toNat hb (by omega)]; omega), v_toNat hb (by omega), v_toNat hb (by omega)] at h
  omega

/-- A byte of the scratch in a window of it. -/
theorem t_in (hb : Base rt S σ xs rm m0) {a n o : Nat} (hn : 0 < n) (ha : a + n ≤ 32 * Kn m0)
    (ho : o < 32 * Kn m0) (h : InRange (To m0 a) n (To m0 o)) : a ≤ o ∧ o < a + n := by
  have := t_wrap hb
  rw [inRange_iff (by rw [t_toNat hb (by omega)]; omega), t_toNat hb (by omega), t_toNat hb ho] at h
  omega

/-- A byte of the slice is in no window of the scratch. -/
theorem v_not_t (hb : Base rt S σ xs rm m0) {a n o : Nat} (hn : 0 < n) (ha : a + n ≤ 32 * Kn m0)
    (ho : o < 32 * xs.length) : ¬InRange (To m0 a) n (Vo m0 o) := fun h => by
  have := t_wrap hb
  have hap := vt_apart hb
  unfold Apart at hap
  rw [inRange_iff (by rw [t_toNat hb (by omega)]; omega), t_toNat hb (by omega), v_toNat hb (by omega)] at h
  omega

/-- A byte of the scratch is in no window of the slice. -/
theorem t_not_v (hb : Base rt S σ xs rm m0) {a n o : Nat} (ha : a + n ≤ 32 * xs.length)
    (ho : o < 32 * Kn m0) : ¬InRange (Vo m0 a) n (To m0 o) := fun h => by
  have := hb.v_end
  have hap := vt_apart hb
  unfold Apart at hap
  rw [inRange_iff (by rw [v_toNat hb (by omega)]; omega), v_toNat hb (by omega), t_toNat hb ho] at h
  omega

/-! ## The leaves -/

/-- A window is a region of a cut where it is born. -/
theorem win_ok (hb : Base rt S σ xs rm m0) {B : Cut2} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : InVS m0 xs (b, n)) (hn : 0 < n) (hro : r ∉ B.ro) (hbn : r ∈ B.born) : RegionOk F σ S m0 B r b n := by
  have hnw : NoWrap b n := (Kit.InVS.ok hb h).1.1.1
  refine .inr (.inr ⟨hro, hbn, hn, hnw, fun i hi => Kit.InVS.vs hb h ?_⟩)
  have hnw' := hnw
  unfold NoWrap at hnw'
  show InRange b n (b + BitVec.ofNat 64 i)
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The regions of a cut with windows.** -/
theorem win_regs (hb : Base rt S σ xs rm m0) {B : Cut2} {g : Nat → BitVec 64} {ws : List (Nat × Nat)}
    (hrs : B.rs = rs0 ++ ws) (hro : B.ro = [1]) (hbn : B.born = (List.range ws.length).map (2 + ·))
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 F) (e18 : g 18 = gotAddr "memcpy")
    (hw : ∀ w ∈ ws, 0 < w.2 ∧ InVS m0 xs (g w.1, w.2))
    (hap : ws.Pairwise fun a b => Apart (g a.1) a.2 (g b.1) b.2) :
    RegsOk F σ S m0 B g ∧ BornApart B g := by
  have get : ∀ {i : Nat} {b : BitVec 64} {n : Nat}, (B.regions g)[2 + i]? = some (b, n) →
      ∃ h : i < ws.length, b = g ws[i].1 ∧ n = ws[i].2 := by
    intro i b n h
    rw [Cut.regions_get, hrs, List.getElem?_append_right (Nat.le_add_right 2 i),
      show 2 + i - rs0.length = i from Nat.add_sub_cancel_left 2 i] at h
    by_cases hi : i < ws.length
    · rw [List.getElem?_eq_getElem hi] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨hi, h1.symm, h2.symm⟩
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)] at h
      cases h
  have bornI : ∀ {r : Nat}, r ∈ B.born → ∃ i, r = 2 + i := fun h => by
    rw [hbn] at h
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    exact ⟨i, rfl⟩
  refine ⟨fun r b n hbr => ?_, fun r r2 b b2 n n2 hne hr hr2 h1 h2 => ?_⟩
  · match r, hbr with
    | 0, hbr =>
      rw [Cut.regions_get, hrs] at hbr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e17]
      exact Kit.frame_regionOk (by rw [hro]; decide) fun h => by obtain ⟨i, h⟩ := bornI h; omega
    | 1, hbr =>
      rw [Cut.regions_get, hrs] at hbr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e18]
      exact Kit.got_ok hb (by rw [hro]; decide) fun h => by obtain ⟨i, h⟩ := bornI h; omega
    | r + 2, hbr =>
      rw [Nat.add_comm] at hbr
      obtain ⟨hi, rfl, rfl⟩ := get hbr
      obtain ⟨h0, hin⟩ := hw _ (List.getElem_mem hi)
      refine win_ok hb hin h0 (fun h => by rw [hro, List.mem_singleton] at h; omega) ?_
      rw [hbn]
      exact List.mem_map.mpr ⟨r, List.mem_range.mpr hi, Nat.add_comm 2 r⟩
  · obtain ⟨i, rfl⟩ := bornI hr
    obtain ⟨j, rfl⟩ := bornI hr2
    obtain ⟨hi, rfl, rfl⟩ := get h1
    obtain ⟨hj, rfl, rfl⟩ := get h2
    rcases Nat.lt_or_ge i j with h | h
    · exact List.pairwise_iff_getElem.mp hap i j hi hj h
    · exact apart_symm (List.pairwise_iff_getElem.mp hap j i hj hi (by omega))

/-- The frame's base and the GOT slot's address after an edge. -/
theorem fixed_edge {k0 : Nat} {σ' : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOkF k0 σ' A B p Sy lim = true) {g : Nat → BitVec 64}
    {d : MachineData} (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 F) :
    gOf σ' (A.envAt k g d) 17 = rspOf m0 - BitVec.ofNat 64 F := by
  show (sv σ' 17).eval _ = _
  rw [fixed_sv (Kit.ww_of_edgeOkF h).2 (by decide)]
  exact e17

/-- The GOT slot's address at a cut. -/
theorem got_at {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) A P g st)
    (hl : A.labels.lookup "memcpy@GOTPCREL" = some 1) (h1 : A.rs[1]? = some (18, 8)) :
    g 18 = gotAddr "memcpy" := by
  have := hA.m.labels "memcpy@GOTPCREL" 1 hl
  rwa [Kit.base_of h1] at this

/-- **A leaf into a cut with windows.** -/
theorem leafW (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {A B : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState}
    {Sy : SState} (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) A (Kit.Pq F rt σ S m0 A Q) g st)
    (hcA : Kit.FrameCut F A) (hcB : Kit.FrameCut F B) {ws : List (Nat × Nat)} (hrs : B.rs = rs0 ++ ws)
    (hro : B.ro = [1]) (hbn : B.born = (List.range ws.length).map (2 + ·)) (hbd : B.bounds = [])
    (hdB : (0, 0, F) ∈ B.dirty) (hm : Match (A.envAt k g st.data) Sy s.data)
    (hpc : s.pc = Host.addrOf (k + B.i)) {σ' : List (Nat × Sym)} {p : Nat}
    (hok : edgeOkF 18 σ' A B p Sy (Kit.writable F A) = true) (e18 : g 18 = gotAddr "memcpy")
    (h18 : sv σ' 18 = .var 18)
    (hw : ∀ w ∈ ws, 0 < w.2 ∧ InVS m0 xs (gOf σ' (A.envAt k g st.data) w.1, w.2))
    (hap : ws.Pairwise fun a b => Apart (gOf σ' (A.envAt k g st.data) a.1) a.2
      (gOf σ' (A.envAt k g st.data) b.1) b.2)
    (hal : AllOf (fun q => q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) s.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) s.data).base q.2.1 + BitVec.ofInt 64 q.2.2) B.aliases)
    (hQ : Q' (gOf σ' (A.envAt k g st.data)) s.data) :
    At2 k m0 F (Kit.Out F σ S m0) (Hv m0) B (Kit.Pq F rt σ S m0 B Q') (gOf σ' (A.envAt k g st.data)) s := by
  have e18' : gOf σ' (A.envAt k g st.data) 18 = gotAddr "memcpy" := by
    show (sv σ' 18).eval _ = _
    rw [h18]; exact e18
  obtain ⟨hreg, hba⟩ := win_regs hb hrs hro hbn (fixed_edge hok (Kit.base17 hA)) e18' hw hap
  exact Kit.next_at hb hS hA hcA hcB hdB hm hpc hok hreg hba (fun q hq => mem_of_allOf hal hq)
    (fun q hq => by rw [hbd] at hq; cases hq) hQ

/-- An alias of a window's start. -/
theorem al0 {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {e : Sym} {r j n : Nat}
    (h : B.rs[r]? = some (j, n)) (he : e.eval (B.envAt k g d) = g j) :
    e.eval (B.envAt k g d) = (B.envAt k g d).base r + BitVec.ofInt 64 0 := by
  rw [Kit.base_of h, he]
  exact (BitVec.add_zero _).symm

/-! ## Memory -/

/-- **A leaf that writes the frame and one window** (region `r`, at `g j`): every other byte of the slice
and the scratch kept. -/
theorem vs_kept1 (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) A P g st) (hcA : Kit.FrameCut F A) {r j n : Nat}
    (hr : A.rs[r]? = some (j, n)) (hm : Match (A.envAt k g st.data) Sy s.data)
    (hw : writesWithin Sy [(0, 0, F), (r, 0, n)] = true) {a : BitVec 64} (ha : Kit.VS m0 a)
    (hout : ¬InRange (g j) n a) : s.data.dmem.get? a = st.data.dmem.get? a := by
  refine hm.sameOutside_within hA.wf hw a fun h => ?_
  obtain ⟨q, hq, b, sz, hbq, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (Kit.VS.ok (F := F) hb ha).2.1
      (Kit.dirty_frame hA hcA ⟨_, List.mem_singleton_self _, b, sz, hbq, h1, h2⟩ |>.ok hb hS).1
  · have hnw := hA.wf.noWrap r b sz hbq
    have hbq' : (A.regions g)[r]? = some (b, sz) := hbq
    rw [Cut.regions_get, hr] at hbq'
    have e : (b, sz) = (g j, n) := (Option.some.inj hbq').symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    dsimp only at h1 h2
    exact hout (by rw [inRange_iff hnw]; omega)

/-- **A leaf that writes the frame**: every byte of the slice and the scratch kept. -/
theorem vs_frame (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) A P g st) (hcA : Kit.FrameCut F A)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hw : writesWithin Sy [(0, 0, F)] = true)
    {a : BitVec 64} (ha : Kit.VS m0 a) : s.data.dmem.get? a = st.data.dmem.get? a :=
  hm.sameOutside_within hA.wf hw a fun h =>
    (Kit.VS.ok (F := F) hb ha).2.1 (Kit.dirty_frame hA hcA h |>.ok hb hS).1

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part
