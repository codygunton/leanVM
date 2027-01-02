module

public import ProverX64V3Clmul.Whir.LigeroOpen.Join
public import ProverX64V3Clmul.Whir.LigeroOpen.Levels
import all ProverX64V3Clmul.Whir.LigeroOpen.EndCuts
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: the frees, the result and the return

`freeO`: a block is freed. `t975` to `t1003`: the blocks that are needed no more are freed, and the result is written (`t990`). `t1008`: the return. `tail`: from `c643`, the rows' tokens, to the return, or a refused allocation.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.Open (Has)
open ProverX64V3Clmul.Whir.Open.GrowVecs (GrowVecsSpec)
open ProverX64V3Clmul.Whir.JoinBytes (JoinSpec)
open ProverAsm.Statement.Commit (cutOf)
open ProverAsm.Model.Merkle (flatStart)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- **The result's 48 bytes**: the `Vec` of the rows, and the `Vec` of the opening's `len` bytes. -/
def Res (v : Vw) (ob jp : BitVec 64) (jc len : Nat) (d : DataMem) : Prop :=
  WordAt d v.r 8 (16 * v.nq) ∧ WordAt d (v.r + BitVec.ofNat 64 8) 8 ob.toNat ∧ WordAt d (v.r + BitVec.ofNat 64 16) 8 (16 * v.nq) ∧
    WordAt d (v.r + BitVec.ofNat 64 24) 8 jc ∧ WordAt d (v.r + BitVec.ofNat 64 32) 8 jp.toNat ∧ WordAt d (v.r + BitVec.ofNat 64 40) 8 len

structure FR [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb jp : BitVec 64) (jc : Nat) (xs : List UInt8) (os : List Obj) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends FZ v ob gp gc lp qb jp jc xs os g d where
  res : Res v ob jp jc xs.length d.dmem

/-- **What phase B returns with**: the caller's registers; of the blocks only the opening's and the rows'; the result. -/
def Left [Kraken.Labels] (x : Fx) (v : Vw) (ob jp : BitVec 64) (jc : Nat) (st' : MachineState) : Prop :=
  st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ (∀ r, calleeSaved r = true → st'.data.regs.get64 r = x.m0.regs.get64 r) ∧ Hp x [(jp, jc), (ob, 384 * v.nq)] st'.data ∧
    SameOutside x.m0.dmem st'.data.dmem (fun q ↦ x.σ0.own q ∨ scratch x.m0 x.S q ∨ x.Wr q ∨ (x.m0.dmem.get? q).isNone ∨ ProverAsm.Statement.Commit.X64.InRegions x.gv q) ∧
    Res v ob jp jc v.opening.length st'.data.dmem ∧ v.opening.length ≤ jc ∧ jc < 2 ^ 63 ∧ BytesAt st'.data.dmem jp v.opening ∧ Has (48 * v.nq) v.outW ob st'.data ∧ (jp, jc) ≠ (ob, 384 * v.nq)

end

public section

local notation "Ev" => Eventually (step1 Host.exe)

section
variable [Host] {x : Fx} {v : Vw} {ob gp lp qb jp : BitVec 64} {gc jc k : Nat} {xs : List UInt8} {os : List Obj} {g : Nat → BitVec 64} {st st1 : MachineState}
variable (hp : Placed code k) (hv : Ok' x v)

local notation "At" => HAt x k

theorem Res.keep {len : Nat} {d d' : DataMem} (hw : In x.Wr v.r 48) (h : Res v ob jp jc len d) (hs : ∀ q, x.Wr q → d'.get? q = d.get? q) : Res v ob jp jc len d' := by
  have w : ∀ {o n : Nat}, o + 8 ≤ 48 → WordAt d (v.r + BitVec.ofNat 64 o) 8 n → WordAt d' (v.r + BitVec.ofNat 64 o) 8 n := fun {o n} ho h1 ↦ by
    have e : ∀ i < 8, d'.get? (v.r + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = d.get? (v.r + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ hs _ (by rw [shift_add]; exact hw.2.2 _ (by omega))
    exact ⟨fun i hi ↦ by rw [e i hi]; exact h1.1 i hi, (Open.wordOf_congr e).trans h1.2⟩
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h
  refine ⟨?_, w (by decide) a1, w (by decide) a2, w (by decide) a3, w (by decide) a4, w (by decide) a5⟩
  have := w (o := 0) (by decide) (by rw [BitVec.add_zero]; exact a0)
  rwa [BitVec.add_zero] at this

/-- **A block is freed.** -/
theorem freeO (hx : Ok x) (hF : x.F = 656) {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {S : SState} {as bs : List Obj} {o : Obj} {i Sr : Nat} (hfree : FreeSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S)
    (h : At A (blks (as ++ o :: bs)) P g st) (hb : Blk (as ++ o :: bs) st.data.dmem) (hm : Match (A.envAt k g st.data) S st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" i))
    (hs : S.reg .rsp = some (.ptr 0 0)) (hrdi : reg st1.data .rdi = o.b.1) (hA : A.born = []) (hi : B.i = i) (hok : callC 656 [] [] A B S [] [] = true) (hG : Good x k B (blks (as ++ bs)) P')
    (hP : ∀ d2 : MachineData, Blk (as ++ bs) d2.dmem → (∀ q, x.Wr q → d2.dmem.get? q = st.data.dmem.get? q) → P' g d2) : Ev (fun st2 ↦ ∃ g', At B (blks (as ++ bs)) P' g' st2) st1 := by
  have hpm := hb.perm List.perm_middle
  have hmem : ∀ y, y ∈ blks (as ++ bs) ↔ y ∈ blks (as ++ o :: bs) ∧ y ≠ o.b := fun y ↦ by
    rw [blks_perm (List.perm_middle (a := o) (l₁ := as) (l₂ := bs)) y]
    have hnd : (o.b :: blks (as ++ bs)).Nodup := hpm.nd
    show _ ↔ y ∈ o.b :: blks (as ++ bs) ∧ _
    rw [List.mem_cons]
    exact ⟨fun hy ↦ ⟨.inr hy, fun e ↦ (List.nodup_cons.mp hnd).1 (e ▸ hy)⟩, fun ⟨h1, h2⟩ ↦ h1.resolve_left h2⟩
  refine (h.free hx hm hpc (B := B) (Stp := fun _ ↦ False) hfree (by rw [hF]; exact hSr) hs (c := o.b) (mem_blks (by simp)) hrdi hmem (h.regs.noblk hA) hi (σ := []) (res := []) (lim := []) (hF.symm ▸ hok) (P' := P') fun d2 hp2 hsm ↦ ?_).mono
    fun st2 h2 ↦ ⟨_, h2.resolve_right id⟩
  have e : gC [] [] [] (A.envAt k g st.data) d2 = g := funext fun _ ↦ rfl
  rw [e]
  have hb2 : Blk (as ++ bs) d2.dmem := ⟨(List.nodup_cons.mp (show (o.b :: blks (as ++ bs)).Nodup from hpm.nd)).2, fun y hy ↦
    y.stay _ _ (fun q hq ↦ hsm q (.inr (.inr ⟨y.b, mem_blks hy, hq⟩)) noW) (hpm.all y (List.mem_cons_of_mem _ hy))⟩
  have hF2 := hP d2 hb2 fun q hq ↦ hsm q (.inr (.inl hq)) noW
  obtain ⟨r1, r2⟩ := hG _ _ hF2 hp2
  exact ⟨r1, r2, hF2⟩

local notation "Fz" => FZ v ob gp gc lp qb jp jc xs
local notation "By" => Obj.bytes jp jc xs

include hp hv

/-- **The known nodes' block is freed.** -/
theorem t975 {Sr : Nat} (hfree : FreeSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) (h : At c975 (blks (By :: osJ v ob gp gc lp qb)) (Fz (osJ v ob gp gc lp qb)) g st) :
    Ev (fun st' ↦ ∃ g', At c979 (blks (By :: (v.locs lp ++ osG v ob gp gc))) (Fz (v.locs lp ++ osG v ob gp gc)) g' st') st := by
  have f := h.p
  have hn := hv.nq0; have hn2 := hv.nq38
  have q := nv_eq (E := c975.envAt k g st.data) (gv f.g2) (nv_lit 0) (by omega) (by decide)
  refine h.at2.walk hp w975 ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ absurd (isT q hl.2.1.1) (by omega), fun st1 hl ↦ ?_, trivial⟩
  exact freeO (as := [By]) (o := .any (qb, 8 * v.nq)) hv.ok hv.F hfree hSr h f.blk hl.1 hl.2.2 r975.1 ((hl.1.regs .rdi _ r975.2).trans f.g38) rfl rfl e975 (gd0 hv fun _ _ h ↦ h.toGh) fun _ hb _ ↦ { f with blk := hb }

/-- **The local tree is freed**, if there is one. -/
theorem t979 {Sr : Nat} (hfree : FreeSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) (h : At c979 (blks (By :: (v.locs lp ++ osG v ob gp gc))) (Fz (v.locs lp ++ osG v ob gp gc)) g st) :
    Ev (fun st' ↦ ∃ g', At c984 (blks (By :: osG v ob gp gc)) (Fz (osG v ob gp gc)) g' st') st := by
  have f := h.p
  by_cases hc : cutOf v.a.N = 0
  · have el : v.locs lp = [] := ite_eq_left hc
    have e0 : v.lc = 0 := ite_eq_left hc
    have q := nv_z (E := c979.envAt k g st.data) (gv f.g37) (by omega)
    rw [el, List.nil_append] at h
    refine h.at2.walk hp w979 ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ .done _ ⟨_, h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e979o fun _ hs ↦ ?_⟩, fun st1 hl ↦ absurd e0 (isF q hl.2.1.1), trivial⟩
    have f' := h.p
    exact { f' with blk := f'.blk.still hs }
  · have el : v.locs lp = [v.locO lp v.lc] := ite_eq_right hc
    have hz := h.hp.size (mem_blks (o := v.locO lp v.lc) (by simp [el]))
    have hz : 0 < 32 * v.lc ∧ 32 * v.lc < 2 ^ 63 := ⟨hz.1, hz.2.1⟩
    have q := nv_z (E := c979.envAt k g st.data) (gv f.g37) (by omega)
    rw [el, List.singleton_append] at h
    refine h.at2.walk hp w979 ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ absurd (isT q hl.2.1.1) (by omega), fun st1 hl ↦ ?_, trivial⟩
    have f' := h.p
    exact freeO (as := [By]) (o := v.locO lp v.lc) hv.ok hv.F hfree hSr h f'.blk hl.1 hl.2.2 r979.1 ((hl.1.regs .rdi _ r979.2).trans f.g36) rfl rfl e979 (gd0 hv fun _ _ h ↦ h.toGh) fun _ hb _ ↦ { f' with blk := hb }

/-- **The groups are freed.** -/
theorem t984 (ht : Tr x v) {Sr : Nat} (hfree : FreeSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) (h : At c984 (blks (By :: osG v ob gp gc)) (Fz (osG v ob gp gc)) g st) :
    Ev (fun st' ↦ ∃ g', At c989 (blks (By :: osL v ob (16 * v.nq))) (Fz (osL v ob (16 * v.nq))) g' st') st := by
  have f := h.p
  have hm : v.grp gp gc ∈ By :: osG v ob gp gc := by simp [osG]
  have h1 : 8 * v.gs.length ≤ 8 * gc := (f.blk.all _ hm).1
  have h2 : 8 * gc < 2 ^ 63 := (h.hp.size (mem_blks hm)).2.1
  have h3 := (ht.counts hv.nq0).1
  have q := nv_eq (E := c984.envAt k g st.data) (gv f.g33) (nv_lit 0) (by omega) (by decide)
  refine h.at2.walk hp w984 ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ absurd (isT q hl.2.1.1) (by omega), fun st1 hl ↦ ?_, trivial⟩
  exact freeO (as := [By]) (o := v.grp gp gc) hv.ok hv.F hfree hSr h f.blk hl.1 hl.2.2 r984.1 ((hl.1.regs .rdi _ r984.2).trans f.g34) rfl rfl e984 (gd0 hv fun _ _ h ↦ h.toGh) fun _ hb _ ↦ { f with blk := hb }

/-- **To the result.** -/
theorem t989 (h : At c989 (blks (By :: os)) (Fz os) g st) : Ev (fun st' ↦ ∃ g', At c990 (blks (By :: os)) (Fz os) g' st') st := by
  have f := h.p
  have hG : Good x k c990 (blks (By :: os)) (Fz os) := fun g _ h hp ↦
    ⟨h.toGh.regs hv hp trivial trivial ⟨.inl (by show In x.Wr (g 5) 48; rw [h.g5]; exact hv.res), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨alias0 rfl, trivial⟩⟩
  exact h.at2.walk hp w989 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ ⟨_, h.to hv.ok hG hv.F hl e989 fun _ hs ↦ { f with blk := f.blk.still hs }⟩, trivial⟩

/-- **The result is written.** -/
theorem t990 (hjc : jc < 2 ^ 63) (h : At c990 (blks (By :: os)) (Fz os) g st) : Ev (fun st' ↦ ∃ g', At c999 (blks (By :: os)) (FR v ob gp gc lp qb jp jc xs os) g' st') st := by
  have f := h.p
  have hn2 := hv.nq38
  have hxl : xs.length ≤ jc := (f.blk.all By List.mem_cons_self).1
  have hb : (c990.regions g)[4]? = some (g 5, 48) := rfl
  have tn : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h ↦ by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
  refine h.at2.walk hp w990 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ ⟨_, h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e990 fun _ hs ↦ ?_⟩, trivial⟩
  have w := fun {o : Nat} {s : Sym} (ho : o + 8 ≤ 48) (hf : ∀ t < 8, findWrite 4 (o + t) w990.S0.mem = some (s, t)) ↦ HAt.wroteW hl.1 (r := 4) (o := o) hb ho hf
  have w0 := w (by decide) fun t ht ↦ (k990 t ht).1
  have w1 := w (by decide) fun t ht ↦ (k990 t ht).2.1
  have w2 := w (by decide) fun t ht ↦ (k990 t ht).2.2.1
  have w3 := w (by decide) fun t ht ↦ (k990 t ht).2.2.2.1
  have w4 := w (by decide) fun t ht ↦ (k990 t ht).2.2.2.2.1
  have w5 := w (by decide) fun t ht ↦ (k990 t ht).2.2.2.2.2
  rw [f.g5] at w0 w1 w2 w3 w4 w5
  rw [gv (E := c990.envAt k g st.data) f.g30, tn (by omega), BitVec.add_zero] at w0
  rw [show (Sym.var 32).eval (c990.envAt k g st.data) = ob from f.g32] at w1
  rw [gv (E := c990.envAt k g st.data) f.g45, tn (by omega)] at w2
  rw [gv (E := c990.envAt k g st.data) f.g51, tn (by omega)] at w3
  rw [show (Sym.var 52).eval (c990.envAt k g st.data) = jp from f.g52] at w4
  rw [gv (E := c990.envAt k g st.data) f.g53, tn (by omega)] at w5
  exact { f with
    blk := f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ ho ↦ offWr hv.ok h.hp (mem_blks ho) hb (by rw [f.g5]; exact hv.res) (Nat.le_refl _)
    res := ⟨w0, w1, w2, w3, w4, w5⟩ }

local notation "Fr" => FR v ob gp gc lp qb jp jc xs

/-- **The rows of the groups are freed.** -/
theorem t999 {Sr : Nat} (hfree : FreeSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) (h : At c999 (blks (By :: osL v ob (16 * v.nq))) (Fr (osL v ob (16 * v.nq))) g st) :
    Ev (fun st' ↦ ∃ g', At c1003 (blks [By, v.out ob (16 * v.nq), v.pos]) (Fr [v.out ob (16 * v.nq), v.pos]) g' st') st := by
  have f := h.p
  have hm : v.rows ∈ By :: osL v ob (16 * v.nq) := by simp [osL]
  have h1 : 8 * (48 * v.ps.length) ≤ 8 * v.rc := (f.blk.all _ hm).1
  have h2 : 8 * v.rc < 2 ^ 63 := (h.hp.size (mem_blks hm)).2.1
  have h3 := hv.n0
  have q := nv_eq (E := c999.envAt k g st.data) (gv f.g26) (nv_lit 0) (by omega) (by decide)
  refine h.at2.walk hp w999 ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ absurd (isT q hl.2.1.1) (by omega), fun st1 hl ↦ ?_, trivial⟩
  exact freeO (as := [By, v.out ob (16 * v.nq), v.pos]) (o := v.rows) (bs := []) hv.ok hv.F hfree hSr h f.blk hl.1 hl.2.2 r999.1 ((hl.1.regs .rdi _ r999.2).trans f.g25) rfl rfl e999 (gd0 hv fun _ _ h ↦ h.toGh)
    fun _ hb hw ↦ { f with blk := hb, res := Res.keep hv.res f.res hw }

/-- **The positions are freed.** -/
theorem t1003 {Sr : Nat} (hfree : FreeSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) (h : At c1003 (blks [By, v.out ob (16 * v.nq), v.pos]) (Fr [v.out ob (16 * v.nq), v.pos]) g st) :
    Ev (fun st' ↦ ∃ g', At c1008 (blks [By, v.out ob (16 * v.nq)]) (Fr [v.out ob (16 * v.nq)]) g' st') st := by
  have f := h.p
  have hm : v.pos ∈ [By, v.out ob (16 * v.nq), v.pos] := by simp
  have h1 : 8 * v.ps.length ≤ 8 * v.pc := (f.blk.all _ hm).1
  have h2 : 8 * v.pc < 2 ^ 63 := (h.hp.size (mem_blks hm)).2.1
  have h3 := hv.n0
  have q := nv_eq (E := c1003.envAt k g st.data) (gv f.g23) (nv_lit 0) (by omega) (by decide)
  refine h.at2.walk hp w1003 ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ absurd (isT q hl.2.1.1) (by omega), fun st1 hl ↦ ?_, trivial⟩
  exact freeO (as := [By, v.out ob (16 * v.nq)]) (o := v.pos) (bs := []) hv.ok hv.F hfree hSr h f.blk hl.1 hl.2.2 r1003.1 ((hl.1.regs .rdi _ r1003.2).trans f.g22) rfl rfl e1003 (gd0 hv fun _ _ h ↦ h.toGh)
    fun _ hb hw ↦ { f with blk := hb, res := Res.keep hv.res f.res hw }

/-- **The return.** -/
theorem t1008 (hxs : xs = v.opening) (hjc : jc < 2 ^ 63) (h : At c1008 (blks [By, v.out ob (16 * v.nq)]) (Fr [v.out ob (16 * v.nq)]) g st) : Ev (Left x v ob jp jc) st := by
  subst hxs
  have f := h.p
  refine h.at2.walk hp w1008 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.leave hv.ok hl.1 (lim := []) hl.2.2 (hv.F.symm ▸ x1008) rfl
  have hb := f.blk.still h5
  have hB := hb.all (.bytes jp jc v.opening) (by simp)
  have hO := (hb.all (v.out ob (16 * v.nq)) (by simp)).2
  refine ⟨h1, h2, h3, h4, h6, Res.keep hv.res f.res fun q hq ↦ h5 q (.inr (.inl hq)) noW, hB.1, hjc, hB.2, ?_, fun e ↦ hb.ne (y := v.out ob (16 * v.nq)) (by simp) e.symm⟩
  rw [show 48 * v.nq = 3 * (16 * v.nq) by omega]
  exact hO

/-- **From the rows' tokens to the return**, or a refused allocation. -/
theorem tail (ht : Tr x v) {Sr kj : Nat} (hmal : MallocSpec x.rt Sr) (hfree : FreeSpec x.rt Sr) (hgr : GrowVecsSpec x.rt Sr) (hj : JoinSpec kj x.rt Sr) (hSr : Sr + 656 ≤ x.S) {tp : BitVec 64} {ts : List (BitVec 64 × List UInt8)}
    (h : At c643 (blks (listO tp v.once.length ts :: (toksO ts ++ v.onceO qb :: (v.locs lp ++ osG v ob gp gc)))) (F643 v ob gp gc lp qb tp ts) g st) :
    Ev (fun st' ↦ (∃ jp jc, Left x v ob jp jc st') ∨ Runtime.AllocAbort st') st := by
  refine (levels_done hp hv ht hmal hgr hSr h).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨tp', tc, ts', g1, h1⟩ | h1
  · refine (t960 hp hv hj hSr h1).bind fun st2 h2 ↦ ?_
    rcases h2 with ⟨jp, jc, g2, -, -, hjc, h2⟩ | h2
    · refine ((t975 hp hv hfree hSr h2).bind fun _ ⟨_, h3⟩ ↦ (t979 hp hv hfree hSr h3).bind fun _ ⟨_, h4⟩ ↦ (t984 hp hv ht hfree hSr h4).bind fun _ ⟨_, h5⟩ ↦ (t989 hp hv h5).bind fun _ ⟨_, h6⟩ ↦
        (t990 hp hv hjc h6).bind fun _ ⟨_, h7⟩ ↦ (t999 hp hv hfree hSr h7).bind fun _ ⟨_, h8⟩ ↦ (t1003 hp hv hfree hSr h8).bind fun _ ⟨_, h9⟩ ↦ t1008 hp hv rfl hjc h9).mono fun _ h ↦ .inl ⟨jp, jc, h⟩
    · exact .done _ (.inr h2)
  · exact .done _ (.inr h1)

end

end

#guard_axioms tail

end ProverX64V3Clmul.Whir.LigeroOpen
