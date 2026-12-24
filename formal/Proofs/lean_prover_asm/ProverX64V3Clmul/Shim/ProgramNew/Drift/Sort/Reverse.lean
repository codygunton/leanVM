module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Find

/-!
# `drift::sort`: a run's reverse, and the run found

`rv_step`: the swap of the run's entries `j` and `i - 1 - j` (`ent_leaf`, `elems_swap`); then the
next swap, or, after the last, the sorted run (`dp`). `rv_run` by induction on the swaps left.
`run_go`: from `f`, the next run at its depth (`dp`) or the short run (`sh`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure03
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv RegsOk BornApart)

set_option Elab.async false

@[expose] public section

/-- **An entry a leaf moved**: the 32 bytes of region `r` from region `r'`'s, word by word. -/
theorem ent_leaf [Kraken.Labels] {E : Env} {Sy : SState} {m : MachineData} (hm : Match E Sy m) {r r' : Nat}
    {b b' : BitVec 64} (hb : E.regions[r]? = some (b, 32)) (hb' : E.regions[r']? = some (b', 32))
    (hw : ∀ o ∈ [0, 8, 16, 24], ∀ t < 8, findWrite r (o + t) Sy.mem = some (.load r' o 8, t)) {e : Ent}
    (he : EntAt E.mem0 b' e) : EntAt m.dmem b e := by
  have hW := (entAt_iff.mp he).2
  have word : ∀ o ∈ [0, 8, 16, 24], ∀ x : Nat, x < 2 ^ 64 → UsizeAt E.mem0 (b' + BitVec.ofNat 64 o) x →
      UsizeAt m.dmem (b + BitVec.ofNat 64 o) x := by
    intro o ho x hx h
    have u := ProverAsm.Bus.X64.Coarsen.usize_leaf (off := o) hm hb (by simp at ho; omega) (hw o ho)
    rwa [show (Sym.load r' o 8).eval E = E.load r' o 8 from rfl, ProverAsm.Bus.X64.Coarsen.load_usize hb' h,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at u
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a => by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨?_, word 8 (by simp) _ hW.2.1 he.2.1, word 16 (by simp) _ hW.2.2.1 he.2.2.1,
    word 24 (by simp) _ hW.2.2.2 he.2.2.2⟩
  have := word 0 (by simp) _ hW.1 (by rw [z]; exact he.1)
  rwa [z] at this

/-- **Two entries swapped**, the others' bytes kept. -/
theorem elems_swap {d d' : DataMem} {v : BitVec 64} {L : List Ent} {i j : Nat} (hi : i < L.length)
    (hj : j < L.length) (h : ElemsAt EntAt 32 d v L) (hwi : EntAt d' (off v (32 * i)) L[j])
    (hwj : EntAt d' (off v (32 * j)) L[i])
    (hrest : ∀ r < L.length, r ≠ i → r ≠ j → ∀ t < 32,
      d'.get? (v + BitVec.ofNat 64 (32 * r + t)) = d.get? (v + BitVec.ofNat 64 (32 * r + t))) :
    ElemsAt EntAt 32 d' v ((L.set i L[j]).set j L[i]) := fun r hr => by
  simp only [List.length_set] at hr
  simp only [List.getElem_set]
  by_cases hrj : j = r
  · subst hrj
    simp only [↓reduceIte]
    exact hwj
  · simp only [hrj, ↓reduceIte]
    by_cases hri : i = r
    · subst hri
      simp only [↓reduceIte]
      exact hwi
    · simp only [hri, ↓reduceIte]
      exact entAt_local _ _ _ _ (h r hr) fun t ht => by
        rw [off, addr_add]; exact hrest r hr (Ne.symm hri) (Ne.symm hrj) t ht

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-- **From `rv`**: one swap, then the next or the sorted run. -/
theorem rv_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) rv (Pq rt σ S m0 rv (PRv m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) rv (Pq rt σ S m0 rv (PRv m0 xs eager)) g' st' ∧
        (g' 42).toNat < (g 42).toNat ∧ g' 23 = g 23) ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 xs eager)) g' st' ∧
        g' 23 = g 23)) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, -, h14, -, -, -, -, -, -⟩ := id hpre
  obtain ⟨-, -, -, -, -, hmg, W, R, rs, ds, j, hl, h23, h26, h35a, h35b, h42a, hj, h40, h41⟩ := hA.p
  obtain ⟨hv, hperm, hruns, hbot, hst, hds⟩ := id hl
  have hlen0 : (W ++ R).length = xs.length := hperm.length_eq
  have hlen := hlen0
  rw [List.length_append] at hlen
  have hn := hb.2.2.1
  have hnw := hb.v_end
  have e17 := Kit.base17 hA
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := rv) (r := 1) (j := 18) (n := 8) rfl] at this
  have hr0 : (rv.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by rw [← e17]; rfl
  have reg2 : (rv.envAt k g st.data).regions[2]? = some (g 40, 32) := rfl
  have reg3 : (rv.envAt k g st.data).regions[3]? = some (g 41, 32) := rfl
  set i := (g 35).toNat with hi
  set c := (g 42).toNat with hc'
  have hji : j + 1 ≤ i - 1 - j := by omega
  -- the run's two entries, in `R` and in the slice
  set j' := i - 1 - j with hj'
  have hjR : j < R.length := by omega
  have hj'R : j' < R.length := by omega
  -- the slice after a swap
  have swap : ∀ {s : MachineState} {Sy : SState}, Match (rv.envAt k g st.data) Sy s.data →
      writesWithin Sy (writable rv) = true →
      (∀ o ∈ [0, 8, 16, 24], ∀ t < 8, findWrite 2 (o + t) Sy.mem = some (.load 3 o 8, t) ∧
        findWrite 3 (o + t) Sy.mem = some (.load 2 o 8, t)) →
      ElemsAt EntAt 32 s.data.dmem (reg m0 .rdi) (W ++ (R.set j R[j']).set j' R[j]) := by
    intro s Sy hm hww hsw
    obtain ⟨hW, hR⟩ := Kit.elems_split hv
    -- a byte of the slice outside the two entries is kept
    have unch : ∀ x, x < 32 * xs.length → (x < 32 * (W.length + j) ∨ 32 * (W.length + j) + 32 ≤ x) →
        (x < 32 * (W.length + j') ∨ 32 * (W.length + j') + 32 ≤ x) →
        s.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 x) = st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 x) := by
      intro x hx h1 h2
      refine hm.sameOutside_within hA.wf hww _ fun h => ?_
      have hVS : Kit.VS m0 (reg m0 .rdi + BitVec.ofNat 64 x) := .inl (by
        rw [inRange_iff (by rw [hn]; omega), toNat_add_ofNat _ _ (by omega), hn]; omega)
      obtain ⟨q, hq, bb, sz, hbq, hq1, hq2⟩ := h
      simp only [writable, List.mem_cons, List.mem_map] at hq
      rcases hq with rfl | ⟨r, hr, rfl⟩
      · exact (Kit.VS.ok (F := F) hb hVS).2.1
          (Kit.dirty_frame hA frameCut_rv ⟨_, List.mem_singleton_self _, bb, sz, hbq, hq1, hq2⟩ |>.ok hb hS).1
      · have hbq' : (rv.regions g)[r]? = some (bb, sz) := hbq
        have hsz : Cfg.sizeAt rv.toCut r = sz := sizeAt_of hbq'
        simp only at hq1 hq2
        rw [hsz] at hq2
        have hr' : r = 2 ∨ r = 3 := by
          rw [show rv.born = [2, 3] from rfl] at hr; simpa using hr
        rcases hr' with rfl | rfl
        · rw [reg2] at hbq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbq)
          rw [h40, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hq1 hq2
          omega
        · rw [reg3] at hbq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbq)
          rw [h41, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hq1 hq2
          omega
    have hW' : ElemsAt EntAt 32 s.data.dmem (reg m0 .rdi) W :=
      ElemsAt.of_eq entAt_local hW fun x hx => unch x (by omega) (.inl (by omega)) (.inl (by omega))
    have ea : EntAt s.data.dmem (off (off (reg m0 .rdi) (32 * W.length)) (32 * j)) R[j'] := by
      have := ent_leaf hm reg2 reg3 (fun o ho t ht => (hsw o ho t ht).1)
        (e := R[j']) (by
          rw [h41]
          have := hR j' hj'R
          rwa [off, off, addr_add, ← Nat.mul_add] at this)
      rw [off, off, addr_add, ← Nat.mul_add]
      rw [h40] at this
      exact this
    have eb : EntAt s.data.dmem (off (off (reg m0 .rdi) (32 * W.length)) (32 * j')) R[j] := by
      have := ent_leaf hm reg3 reg2 (fun o ho t ht => (hsw o ho t ht).2)
        (e := R[j]) (by
          rw [h40]
          have := hR j hjR
          rwa [off, off, addr_add, ← Nat.mul_add] at this)
      rw [off, off, addr_add, ← Nat.mul_add]
      rw [h41] at this
      exact this
    have hR' := elems_swap hjR hj'R hR ea eb fun r hr h1 h2 t ht => by
      rw [off, addr_add, show 32 * W.length + (32 * r + t) = 32 * (W.length + r) + t by ring]
      exact unch _ (by omega) (by omega) (by omega)
    exact Kit.elems_append hW' hR'
  have hperm' : (W ++ (R.set j R[j']).set j' R[j]).Perm xs :=
    ((List.set_set_perm hjR hj'R).append_left W).trans hperm
  have hlen' : ((R.set j R[j']).set j' R[j]).length = R.length := by simp
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRv ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the next swap
    have c0 : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 42) (.lit 1)) (.lit 0)).eval (rv.envAt k g st.data) = decide (c - 1 = 0) :=
      cmpEq (E := (rv.envAt k g st.data)) (sub1_toNat (E := (rv.envAt k g st.data)) (a := .var 42) rfl h42a) rfl
    have h1 : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var 42) (.lit 1)) (.lit 0))).eval (rv.envAt k g st.data) = true := hc.1
    rw [ev_not, c0, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    have h35n : (gOf σRvN (rv.envAt k g st.data) 35).toNat = i := rfl
    have h42' : (gOf σRvN (rv.envAt k g st.data) 42).toNat = c - 1 := sub1_toNat (E := (rv.envAt k g st.data)) (a := .var 42) rfl h42a
    have e40 : gOf σRvN (rv.envAt k g st.data) 40 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + (j + 1))) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 40) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h40]
      exact addr_c (by ring)
    have e41 : gOf σRvN (rv.envAt k g st.data) 41 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + (i - 1 - (j + 1)))) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (g 41) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h41]
      exact addr_m32 (by omega)
    obtain ⟨hww, -⟩ := Kit.ww_of_edgeOkF okRvRv
    refine .done _ (.inl ⟨_, leafRv hb hS hA frameCut_rv hm hpc okRvRv e17 e18 e40 e41 (by omega) (by omega)
      (.inl (by omega))
      ⟨hmg, W, _, rs, ds, j + 1, ⟨swap hm hww wRv_swap.1, hperm', hruns, hbot,
          stackAt_leaf hm hr0 wRun_stack.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst hds, hds⟩,
        h23, h26, h35a, by rw [hlen']; exact h35b, by omega, by rw [h42']; exact (by omega : j + 1 + (c - 1) = i / 2),
        e40, e41⟩, by rw [h42']; omega, rfl⟩)
  · -- the last swap: the sorted run
    have c0 : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 42) (.lit 1)) (.lit 0)).eval (rv.envAt k g st.data) = decide (c - 1 = 0) :=
      cmpEq (E := (rv.envAt k g st.data)) (sub1_toNat (E := (rv.envAt k g st.data)) (a := .var 42) rfl h42a) rfl
    obtain ⟨hww, -⟩ := Kit.ww_of_edgeOkF okRvDp
    set R' := (R.set j R[j']).set j' R[j] with hR'
    have hN : (R'.take i).length = i := List.length_take_of_le (by omega)
    have h33 : (gOf σRnSorted (rv.envAt k g st.data) 33).toNat = 2 * (R'.take i).length + 1 := by
      rw [hN]; exact sorted2_toNat (E := (rv.envAt k g st.data)) (x := .var 35) rfl (by omega)
    refine .done _ (.inr ⟨_, leaf0 hb hS hA frameCut_rv frameCut_dp rfl rfl rfl rfl rfl (by decide) hm hpc okRvDp
      e17 e18 ⟨hmg, W, R'.take i, R'.drop i, rs, ds, ?_, by rw [h33]; exact runOk_sorted _,
        fun h => absurd h (List.ne_nil_of_length_pos (by omega)), h23, h26, by omega⟩, rfl⟩)
    rw [List.take_append_drop]
    exact ⟨swap hm hww wRv_swap.2, hperm', hruns, hbot,
      stackAt_leaf hm hr0 wRun_stack.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hst hds, hds⟩

/-- **The reverse runs** to the sorted run. -/
theorem rv_run (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, (g 42).toNat = n →
      At2 k m0 F (Out σ S m0) (Hv m0) rv (Pq rt σ S m0 rv (PRv m0 xs eager)) g st →
      Eventually (step1 Host.exe) (fun st' =>
        ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 xs eager)) g' st' ∧ g' 23 = g 23) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hn hA
    refine Eventually.bind (rv_step hp hS hpre hA) fun s h => ?_
    rcases h with ⟨g', hA', hlt, e23⟩ | h
    · exact (ih _ (by omega) rfl hA').mono fun _ ⟨g2, h2, e2⟩ => ⟨g2, h2, e2.trans e23⟩
    · exact .done _ h

/-- **From the run found** to the sorted run. -/
theorem rn_go (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) rn (Pq rt σ S m0 rn (PRn m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 xs eager)) g' st' ∧ g' 23 = g 23) st := by
  refine Eventually.bind (rn_step hp hS hpre hA) fun s h => ?_
  rcases h with h | ⟨g', hA', e23⟩
  · exact .done _ h
  · exact (rv_run hp hS hpre _ rfl hA').mono fun _ ⟨g2, h2, e2⟩ => ⟨g2, h2, e2.trans e23⟩

/-- **`find_existing_run`**: from the rest's first two entries, the next run at its depth or the
short run. -/
theorem run_go (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) f (Pq rt σ S m0 f (PF m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 xs eager)) g' st' ∧ g' 23 = g 23) ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) sh (Pq rt σ S m0 sh (PSh m0 xs eager)) g' st' ∧
        g' 23 = g 23)) st := by
  have scan : ∀ {s : MachineState}, ((∃ g', At2 k m0 F (Out σ S m0) (Hv m0) sh (Pq rt σ S m0 sh (PSh m0 xs eager)) g' s ∧
        g' 23 = g 23) ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) rn (Pq rt σ S m0 rn (PRn m0 xs eager)) g' s ∧ g' 23 = g 23)) →
      Eventually (step1 Host.exe) (fun st' =>
        (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 xs eager)) g' st' ∧ g' 23 = g 23) ∨
        (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) sh (Pq rt σ S m0 sh (PSh m0 xs eager)) g' st' ∧
          g' 23 = g 23)) s := fun h => by
    rcases h with h | ⟨g', hA', e23⟩
    · exact .done _ (.inr h)
    · exact (rn_go hp hS hpre hA').mono fun _ ⟨g2, h2, e2⟩ => .inl ⟨g2, h2, e2.trans e23⟩
  refine Eventually.bind (f_step hp hS hpre hA) fun s h => ?_
  rcases h with h | ⟨g', hA', e23⟩ | ⟨g', hA', e23⟩ | ⟨g', hA', e23⟩
  · exact .done _ (.inl h)
  · refine Eventually.bind (a0_run hp hS hpre _ rfl hA') fun s' h' => scan ?_
    rcases h' with ⟨g2, h2, e2⟩ | ⟨g2, h2, e2⟩
    · exact .inl ⟨g2, h2, e2.trans e23⟩
    · exact .inr ⟨g2, h2, e2.trans e23⟩
  · refine Eventually.bind (d0_run hp hS hpre _ rfl hA') fun s' h' => scan ?_
    rcases h' with ⟨g2, h2, e2⟩ | ⟨g2, h2, e2⟩
    · exact .inl ⟨g2, h2, e2.trans e23⟩
    · exact .inr ⟨g2, h2, e2.trans e23⟩
  · exact (rv_run hp hS hpre _ rfl hA').mono fun _ ⟨g2, h2, e2⟩ => .inl ⟨g2, h2, e2.trans e23⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
