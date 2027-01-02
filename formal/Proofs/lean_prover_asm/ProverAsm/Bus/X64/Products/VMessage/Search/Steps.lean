module

public import ProverAsm.Bus.X64.Products.VMessage.Search.Walks
public import ProverAsm.Bus.X64.Products.VMessage.Inv

/-!
# `vertical::message`'s task: whether the runs cover the group

`covered(ones, 16 j..16 j + 16)` (`Vertical.covered`), the binary search the code inlines
(`Closure.KitSearch`): from the loop's body `lc` (`l_step`) to the probe `sp`, the last probe `sf`
or, no run, `sn`; the probe's loop (`p_step`), the last probe (`f_step`), the run's end (`e_step`).
A covered group goes to the loop's head with the group done (`msgAt_covered`); the others to `sn`.

`lstep`: a leaf of the loop at its next cut, `LP` carried with the ghosts below 32 and from 300 on
kept.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.ProductsInto (badd)
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- At cut `c`: `LP` for group `j`, the groups below `n` done, and `X` of the ghosts. -/
def AtL [Host] (k S : Nat) (values : Array E) (ones : List (Nat × Nat)) (eq : SplitEq) (task : Nat)
    (m0 : MachineData) (c : Cut2) (j n : Nat) (X : (Nat → BitVec 64) → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) c
    (fun g d => LP S values ones eq task m0 j n g d ∧ X g) g st

end

public section

theorem lookup_none_of_ne {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) : σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨a, s⟩ := q
    have ha : (j == a) = false := beq_eq_false_iff_ne.mpr fun e => h (a, s) List.mem_cons_self e.symm
    simp only [List.lookup, ha]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- The group's start, `16 j`, and the next, are words. -/
theorem LoopQ.grp_lt {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq} {task : Nat}
    {m0 : MachineData} {j : Nat} {m : Vertical.Message} {g : Nat → BitVec 64} (h : LoopQ values ones eq task m0 j m g)
    (hv : 24 * values.size < 2 ^ 63) : 1536 * j + 1536 < 2 ^ 64 := by
  have := h.hi
  have : lastG values task ≤ (values.size + 63) / 64 := Nat.min_le_right _ _
  omega

/-- A cut with no region past the base ones. -/
theorem no_new8 [Kraken.Labels] {B : Cut2} (hB : B.rs.length = 8) {g : Nat → BitVec 64} {r : Nat}
    {b : BitVec 64} {len : Nat} (hr : 8 ≤ r) (h : (B.regions g)[r]? = some (b, len)) : False := by
  rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at h; cases h

/-- A cut's one region past the base ones, at ghost `x`. -/
theorem new8 [Kraken.Labels] {B : Cut2} {x n : Nat} (hB : B.rs.drop 8 = [(x, n)]) {g : Nat → BitVec 64} {r : Nat}
    {b : BitVec 64} {len : Nat} (hr : 8 ≤ r) (h : (B.regions g)[r]? = some (b, len)) :
    r = 8 ∧ b = g x ∧ len = n := by
  rw [Cut.regions_get] at h
  have e : B.rs[r]? = (B.rs.drop 8)[r - 8]? := by rw [List.getElem?_drop]; congr 1; omega
  rw [e, hB] at h
  match hj' : r - 8, h with
  | 0, h =>
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by omega, h.1.symm, h.2.symm⟩
  | _ + 1, h => simp at h

section
variable [Host] {rt : Runtime} {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
  {task : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S [(reg m0 .rdi, 96)] m0)]

/-- **A leaf of the loop at its next cut**: `LP` carried, the edge setting ghosts 32 to 299 only. -/
theorem lstep (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S) {A B : Cut2}
    {j n n' : Nat} {X X' : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) A
      (fun g d => LP S values ones eq task m0 j n g d ∧ X g) g st)
    (hAr : A.rs.take 8 = baseRs) (hBr : B.rs.take 8 = baseRs)
    {al : List (Sym × Nat × Int)} (hBal : B.aliases = (.ptr 6 (-8), 7, 0) :: al)
    {bs : List (Sym × Nat)} (hBbd : B.bounds = alignB ++ bs)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A B 8 Sy dirtyB = true ∧ (A.dirty ++ dirtyB).all (covered σ [] A B) = true)
    (hkeys : ∀ q ∈ σ, 32 ≤ q.1 ∧ q.1 < 300)
    (ks : List Kd) (hks : kindsOk B ks 8 = true) (hks0 : ks.take 8 = ksB)
    (hnew : ∀ r b len, 8 ≤ r → (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, len) →
      InK S inp (outs m0) labRs m0 (ks.getD r .frm) b len ∧ 0 < len)
    (hal : ∀ q ∈ al, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
        (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ bs, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hn : msgAt values ones eq task n' = msgAt values ones eq task n)
    (hX : X' (gOf σ (A.envAt k g st.data))) :
    At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) B
      (fun g d => LP S values ones eq task m0 j n' g d ∧ X' g) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨⟨⟨-, hQ⟩, ⟨h22, h21, h19⟩, hI⟩, -⟩ := hA.p
  have keep : ∀ i, (i < 32 ∨ 300 ≤ i) → gOf σ (A.envAt k g st.data) i = g i := fun i hi =>
    gOf_none (lookup_none_of_ne fun q hq e => by have := hkeys q hq; omega)
  have hr := fstep (Q' := fun g' _ => LoopQ values ones eq task m0 j (msgAt values ones eq task n') g' ∧ BaseG g' ∧
      AccInv accFacts g' (msgN (msgAt values ones eq task n').sums) ∧ X' g')
    hpre hS hA (fun h => h.1.1.1) hAr hBr hBal hBbd hm hpc hok.1
    (List.append_nil _).symm (fun a h => by obtain ⟨q, hq, -⟩ := h; cases hq)
    (List.all_eq_true.mpr fun i hi => by
      rw [beq_iff_eq]
      exact lookup_none_of_ne fun q hq e => by
        have := hkeys q hq; have := List.mem_range.mp hi; omega)
    (by decide) hok.2 ks hks hks0 hnew (fun _ => hal) hbd
    ⟨(hn ▸ hQ).keep (fun i hi => keep i (by omega)) (fun i hi => keep _ (by omega)),
      ⟨by rw [keep 22 (by omega), keep 21 (by omega)]; exact h22, by rw [keep 21 (by omega)]; exact h21,
        by rw [keep 19 (by omega)]; exact h19⟩,
      by rw [hn]; exact accInv_ext (fun i hi => keep (300 + i) (by omega)) hI, hX⟩
  exact { hr with p := ⟨⟨⟨hr.p.1, hr.p.2.1⟩, hr.p.2.2.1, hr.p.2.2.2.1⟩, hr.p.2.2.2.2⟩ }

/-- The run's region at a search cut: its bytes `[0, n)` of run `i` from `o`. -/
theorem run_new (hpre : VMessagePre rt S values ones eq task inp m0) {B : Cut2} {n : Nat}
    (hB : B.rs.drop 8 = [(44, n)]) {g' : Nat → BitVec 64} {i o : Nat} (hi : i < ones.length)
    (ho : o + n ≤ 16) (hn : 0 < n) (h44 : g' 44 = envW m0 2 + BitVec.ofNat 64 (16 * i + o)) :
    ∀ r b len, 8 ≤ r → (B.regions g')[r]? = some (b, len) →
      InK S inp (outs m0) labRs m0 (ksS.getD r .frm) b len ∧ 0 < len := by
  intro r b len hr h
  obtain ⟨rfl, rfl, rfl⟩ := new8 hB hr h
  rw [h44]
  exact run_obj hpre hi ho hn

/-- The alias of a search cut's run. -/
theorem alias8 {B : Cut2} {n : Nat} (hB : B.rs[8]? = some (44, n)) {a : Sym} {g' : Nat → BitVec 64}
    {d : MachineData} (ha : a.eval (B.envAt k g' d) = g' 44) :
    ∀ q ∈ [(a, 8, (0 : Int))], q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  rw [ha, Env.base_eq (show (B.envAt k g' d).regions[8]? = some (g' 44, n) by
    show (B.regions g')[8]? = _; rw [Cut.regions_get, hB]; rfl)]
  show g' 44 = g' 44 + BitVec.ofInt 64 0
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Host] in
/-- The search's start, `16 j`, from the group's ghost. -/
theorem s38 {g : Nat → BitVec 64} {j : Nat} (h29 : (g 29).toNat = j) (hj : 16 * j < 2 ^ 64) :
    BinOp.apply .shl .W64 (g 29) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * j) := by
  rw [shl4v _ (by rw [h29]; exact hj), h29]

/-- **The loop's body**: no run (to `sn`, not covered), one (to the last probe), more (to the
probe). -/
theorem l_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) lc
      (fun g d => LP S values ones eq task m0 j j g d ∧ True) g st) :
    Eventually C.tr (fun st =>
      AtL k S values ones eq task m0 sn j j (fun _ => Vertical.covered ones (16 * j) (16 * j + 16) = false) st ∨
      AtL k S values ones eq task m0 sp j j (Probe 31 ones (envW m0 2) (16 * j)) st ∨
      AtL k S values ones eq task m0 sf j j (Last 31 ones (envW m0 2) (16 * j)) st) st := by
  obtain ⟨⟨⟨-, hQ⟩, -, -⟩, -⟩ := hA.p
  have hj := hQ.grp_lt hpre.2.2.2.1
  have h28 : g 28 = BitVec.ofNat 64 ones.length := by rw [ofNat_toNat64 (g 28), hQ.e28]
  have hlen := ones_len hpre (by omega)
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.1.1) (cuts := scuts) (jt := jt) wL ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no run
    have c := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 28) (g 28)) (BitVec.ofNat 64 0) = true at c
    rw [ProverAsm.Bus.X64.ProductsInto.band, BitVec.and_self, h28, ProverAsm.Bus.X64.ProductsInto.beq64,
      beq_iff_eq] at c
    have hl0 := ofNat_inj (by omega) (by decide) c
    refine .done _ (.inl ⟨_, lstep (B := sn) hpre hS hA rfl rfl rfl rfl hm hpc eL0 (by simp) ksB (by decide) rfl
      (fun r b len hr h => (no_new8 rfl hr h).elim) (fun q hq => by cases hq) (fun q hq => by cases hq) rfl ?_⟩)
    rw [List.eq_nil_of_length_eq_zero hl0]
    rfl
  · -- more runs: the probe
    have c1 := hc.1
    change (!CmpOp.apply .eq .W64 (g 28) (BitVec.ofNat 64 1)) = true at c1
    have c2 := hc.2.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 28) (g 28)) (BitVec.ofNat 64 0) = false at c2
    rw [h28, ProverAsm.Bus.X64.ProductsInto.beq64, Bool.not_eq_true', beq_eq_false_iff_ne] at c1
    rw [ProverAsm.Bus.X64.ProductsInto.band, BitVec.and_self, h28, ProverAsm.Bus.X64.ProductsInto.beq64,
      beq_eq_false_iff_ne] at c2
    have hl2 : 1 < ones.length := by
      have a1 : ones.length ≠ 1 := fun e => c1 (by rw [e])
      have a0 : ones.length ≠ 0 := fun e => c2 (by rw [e])
      omega
    let env := lc.envAt k g st.data
    have hh : hlfL.eval env = BitVec.ofNat 64 (ones.length / 2) := by
      show BinOp.apply .shr .W64 (g 28) (BitVec.ofNat 64 1) = _
      rw [h28, shr1n (by omega)]
    have h16 : BinOp.apply .shl .W64 (hlfL.eval env) (BitVec.ofNat 64 4) =
        BitVec.ofNat 64 (16 * (ones.length / 2)) := by
      rw [hh, shl4n (by omega)]
    have e40 : (gOf σL1 env 40).toNat = 0 := rfl
    have e41 : (gOf σL1 env 41).toNat = ones.length := by show (g 28).toNat = _; exact hQ.e28
    have G44 : gOf σL1 env 44 = envW m0 2 + BitVec.ofNat 64 (16 * (ones.length / 2)) := by
      show BinOp.apply .add .W64 (g 31) (BinOp.apply .shl .W64 (hlfL.eval env) (BitVec.ofNat 64 4)) = _
      rw [badd, h16, hQ.e31]
    have hP : Probe 31 ones (envW m0 2) (16 * j) (gOf σL1 env) := by
      refine ⟨hQ.e31, s38 hQ.grp (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [e40, e41]; exact bs_init _ (by omega)
      · rw [e41]; exact hl2
      · rw [e41]; exact hh
      · rw [e40, e41, Nat.zero_add]; exact hh
      · rw [e40, e41, Nat.zero_add]; exact h16
      · rw [e40, e41, Nat.zero_add]; exact G44
    refine .done _ (.inr (.inl ⟨_, lstep (B := sp) hpre hS hA rfl rfl rfl rfl hm hpc eL1 (by simp [σL1]) ksS sp_kinds rfl
      (run_new hpre (i := ones.length / 2) (o := 0) rfl (by omega) (by decide) (by decide)
        (by rw [Nat.add_zero]; exact G44))
      (alias8 rfl (by
        show BinOp.apply .add .W64 (gOf σL1 env 31) (gOf σL1 env 43) = _
        rw [badd, hP.pb, hP.mid16, hP.run]))
      (fun q hq => by cases hq) rfl hP⟩))
  · -- one run: the last probe
    have c1 := hc.1
    change (!CmpOp.apply .eq .W64 (g 28) (BitVec.ofNat 64 1)) = false at c1
    rw [h28, ProverAsm.Bus.X64.ProductsInto.beq64, Bool.not_eq_false', beq_iff_eq] at c1
    have hl1 := ofNat_inj (by omega) (by decide) c1
    let env := lc.envAt k g st.data
    have G44 : gOf σL2 env 44 = envW m0 2 + BitVec.ofNat 64 (16 * 0) := by
      show BinOp.apply .add .W64 (g 31) (BitVec.ofNat 64 0) = _
      rw [badd, hQ.e31]
    have e39 : (gOf σL2 env 39).toNat = 0 := rfl
    have hL : Last 31 ones (envW m0 2) (16 * j) (gOf σL2 env) := by
      refine ⟨hQ.e31, s38 hQ.grp (by omega), ?_, ?_, ?_⟩
      · rw [e39]; have := bs_init (l := ones) (16 * j) (by omega); rwa [hl1] at this
      · rw [e39]; rfl
      · rw [e39]; exact G44
    refine .done _ (.inr (.inr ⟨_, lstep (B := sf) hpre hS hA rfl rfl rfl rfl hm hpc eL2 (by simp [σL2]) ksS sf_kinds rfl
      (run_new hpre (i := 0) (o := 0) rfl (by omega) (by decide) (by decide) (by rw [Nat.add_zero]; exact G44))
      (alias8 rfl (by
        show BinOp.apply .add .W64 (gOf σL2 env 31) (gOf σL2 env 43) = _
        rw [badd, hL.pb, hL.base16, hL.run]))
      (fun q hq => by cases hq) rfl hL⟩))

/-- **The probe**: the search halves its range (ghost 41), to the probe again or, one run left, to
the last probe. -/
theorem p_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) sp
      (fun g d => LP S values ones eq task m0 j j g d ∧ Probe 31 ones (envW m0 2) (16 * j) g) g st) :
    Eventually C.tr (fun st =>
      (∃ g', At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) sp
        (fun g d => LP S values ones eq task m0 j j g d ∧ Probe 31 ones (envW m0 2) (16 * j) g) g' st ∧
        (g' 41).toNat < (g 41).toNat) ∨
      AtL k S values ones eq task m0 sf j j (Last 31 ones (envW m0 2) (16 * j)) st) st := by
  obtain ⟨⟨⟨hB, hQ⟩, -, -⟩, hP⟩ := hA.p
  have hj := hQ.grp_lt hpre.2.2.2.1
  have hlen := ones_len hpre (by omega)
  have hmid := hP.mid_lt
  let env := sp.envAt k g st.data
  have hb8 : env.base 8 = envW m0 2 + BitVec.ofNat 64 (16 * ((g 40).toNat + (g 41).toNat / 2)) := by
    rw [Env.base_eq (show env.regions[8]? = some (g 44, 16) from rfl), hP.run]
  obtain ⟨hagain, hlast⟩ := probe_step (A := sp) (r := 8) (k := k) (d := st.data) (by decide) hP
    hpre.2.2.2.2.2.1 hlen (by omega) (run_lt hpre hmid).1 rfl ((run_load hpre (by omega) hB rfl hmid).1 hb8)
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.1.1) (cuts := scuts) (jt := jt) wP ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hQ' := hagain hc.1
    have hdec : (gOf (σP1 8 31) env 41).toNat < (g 41).toNat := by
      show (BinOp.apply .sub .W64 (g 41) (g 42)).toNat < _
      have hbig := hP.big
      rw [hP.half, ProverAsm.Bus.X64.ProductsInto.bsub, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
      omega
    refine .done _ (.inl ⟨_, lstep (B := sp) hpre hS hA rfl rfl rfl rfl hm hpc eP1 (by simp [σP1]) ksS sp_kinds rfl
      (run_new hpre (i := (gOf (σP1 8 31) env 40).toNat + (gOf (σP1 8 31) env 41).toNat / 2) (o := 0) rfl
        hQ'.mid_lt (by decide) (by decide) (by rw [Nat.add_zero]; exact hQ'.run))
      (alias8 rfl (by
        show BinOp.apply .add .W64 (gOf (σP1 8 31) env 31) (gOf (σP1 8 31) env 43) = _
        rw [badd, hQ'.pb, hQ'.mid16, hQ'.run]))
      (fun q hq => by cases hq) rfl hQ', hdec⟩)
  · have hL := hlast hc.1
    refine .done _ (.inr ⟨_, lstep (B := sf) hpre hS hA rfl rfl rfl rfl hm hpc eP2 (by simp [σP2]) ksS sf_kinds rfl
      (run_new hpre (i := (gOf (σP2 8 31) env 39).toNat) (o := 0) rfl hL.lt (by decide) (by decide)
        (by rw [Nat.add_zero]; exact hL.run))
      (alias8 rfl (by
        show BinOp.apply .add .W64 (gOf (σP2 8 31) env 31) (gOf (σP2 8 31) env 43) = _
        rw [badd, hL.pb, hL.base16, hL.run]))
      (fun q hq => by cases hq) rfl hL⟩)

/-- **The last probe**: the index 0 (not covered, to `sn`), else to the run's end. -/
theorem f_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) sf
      (fun g d => LP S values ones eq task m0 j j g d ∧ Last 31 ones (envW m0 2) (16 * j) g) g st) :
    Eventually C.tr (fun st =>
      AtL k S values ones eq task m0 sn j j (fun _ => Vertical.covered ones (16 * j) (16 * j + 16) = false) st ∨
      AtL k S values ones eq task m0 se j j (End 31 ones (envW m0 2) (16 * j)) st) st := by
  obtain ⟨⟨⟨hB, hQ⟩, -, -⟩, hL⟩ := hA.p
  have hj := hQ.grp_lt hpre.2.2.2.1
  have hlen := ones_len hpre (by omega)
  have hbl := hL.lt
  let env := sf.envAt k g st.data
  have hb8 : env.base 8 = envW m0 2 + BitVec.ofNat 64 (16 * (g 39).toNat) := by
    rw [Env.base_eq (show env.regions[8]? = some (g 44, 16) from rfl), hL.run]
  obtain ⟨hnone, hend⟩ := last_step (A := sf) (r := 8) (k := k) (d := st.data) (by decide) hL
    hpre.2.2.2.2.2.1 hlen (by omega) (run_lt hpre hbl).1 rfl ((run_load hpre (by omega) hB rfl hbl).1 hb8)
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.1.1) (cuts := scuts) (jt := jt) wF ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl ⟨_, lstep (B := sn) hpre hS hA rfl rfl rfl rfl hm hpc eF0 (by simp) ksB (by decide) rfl
      (fun r b len hr h => (no_new8 rfl hr h).elim) (fun q hq => by cases hq) (fun q hq => by cases hq) rfl (hnone hc.1)⟩)
  · have hE := hend hc.1
    refine .done _ (.inr ⟨_, lstep (B := se) hpre hS hA rfl rfl rfl rfl hm hpc eF1 (by simp [σE]) ksS se_kinds rfl
      (run_new hpre (i := pp ones (16 * j) - 1) (o := 8) rfl hE.lt (by decide) (by decide) hE.run)
      (alias8 rfl (by
        show BinOp.apply .add .W64 (BinOp.apply .add .W64 (gOf (σE 8 31) env 31) (gOf (σE 8 31) env 43))
          (BitVec.ofNat 64 18446744073709551608) = _
        rw [badd, badd, hE.pb, hE.idx, hE.run]
        exact end_off _ hE.pos))
      (fun q hq => by cases hq) rfl hE⟩)

/-- **The run's end**: covered, to the loop's head with the group done; else to `sn`. -/
theorem e_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) se
      (fun g d => LP S values ones eq task m0 j j g d ∧ End 31 ones (envW m0 2) (16 * j) g) g st) :
    Eventually C.tr (fun st =>
      AtL k S values ones eq task m0 head j (j + 1) (fun _ => True) st ∨
      AtL k S values ones eq task m0 sn j j (fun _ => Vertical.covered ones (16 * j) (16 * j + 16) = false) st) st := by
  obtain ⟨⟨⟨hB, hQ⟩, -, -⟩, hE⟩ := hA.p
  have hj := hQ.grp_lt hpre.2.2.2.1
  have hi := hE.lt
  let env := se.envAt k g st.data
  have hb8 : env.base 8 = envW m0 2 + BitVec.ofNat 64 (16 * (pp ones (16 * j) - 1) + 8) := by
    rw [Env.base_eq (show env.regions[8]? = some (g 44, 8) from rfl), hE.run]
  have hcov := end_test (A := se) (k := k) (d := st.data) hE (by omega) (run_lt hpre hi).2
    ((run_load hpre (by omega) hB rfl hi).2 hb8)
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.1.1) (cuts := scuts) (jt := jt) wE ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have c := hc.1
    change (!CmpOp.apply .ult .W64 (env.load 8 0 8) (g 38)) = true at c
    rw [hcov, Bool.not_not] at c
    exact .done _ (.inl ⟨_, lstep (B := head) hpre hS hA rfl rfl rfl rfl hm hpc eE0 (by simp) ksB (by decide) rfl
      (fun r b len hr h => (no_new8 rfl hr h).elim) (fun q hq => by cases hq) (fun q hq => by cases hq) (msgAt_covered hQ.lo c) trivial⟩)
  · have c := hc.1
    change (!CmpOp.apply .ult .W64 (env.load 8 0 8) (g 38)) = false at c
    rw [hcov, Bool.not_not] at c
    exact .done _ (.inr ⟨_, lstep (B := sn) hpre hS hA rfl rfl rfl rfl hm hpc eE1 (by simp) ksB (by decide) rfl
      (fun r b len hr h => (no_new8 rfl hr h).elim) (fun q hq => by cases hq) (fun q hq => by cases hq) rfl c⟩)

end

end

end ProverAsm.Bus.X64.Products.VMessage
