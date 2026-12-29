module

public import ProverAsm.Bus.X64.Sort.SmallE.Into

/-!
# `small_sort_general<(usize, F192)>`: the edges out of an insertion step

`tmp`'s words in the ghosts `37` to `40` (`TmpIs`): read from an element (`tmp_of`), kept (`TmpIs.congr`), stored
(`tmp_put`). The edges every insertion leaf shares, from any cut `A` whose leaf has stored `tmp` or kept the step's
element (`LeftDone`, `RightDone`): to the next element's head (`left_to_la`, `right_to_ra`), from the left half to the
right half's head (`left_to_ra`), to the merge (`to_mg`); and into a hole (`left_to_lb`, `left_to_lz`, `right_to_rb`,
`right_to_rz`).
-/

namespace ProverAsm.Bus.X64.Sort.SmallE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey ProverAsm.Bus.X64.Sort.SmallP
open ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure03
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## `tmp` -/

/-- `tmp`'s words kept. -/
theorem TmpIs.congr {g g' : Nat → BitVec 64} {x : TE} (h : ∀ w < 4, g' (37 + w) = g (37 + w)) (ht : TmpIs g x) :
    TmpIs g' x :=
  fun d a hb => ht d a fun j hj => by rw [hb j hj, h (j / 8) (by omega)]

section
variable [Kraken.Labels] {E : Env}

/-- `tmp` read from region `r`'s element: its words the element's. -/
theorem tmp_of {g : Nat → BitVec 64} {r : Nat} {x : TE} (hw : ∀ w < 4, g (37 + w) = E.load r (8 * w) 8)
    (hx : UsizeEAt E.mem0 (E.base r + BitVec.ofNat 64 0) x) : TmpIs g x :=
  fun _ _ hb => copy_bytes usizeEAt_moves usizeEAt_mapped (E := E) (r' := r) (o' := 0)
    (fun i hi => by rw [hb i hi, hw (i / 8) (by omega), Nat.zero_add]) hx

/-- **`tmp` stored** by a leaf's writes at byte `o` of region `r`. -/
theorem tmp_put {Sy : SState} {d : MachineData} (hm : Match E Sy d) {r o n : Nat} {b : BitVec 64}
    (hr : E.regions[r]? = some (b, n)) (hc : cpE Sy r o tmpG = true) (hon : o + 32 ≤ n) {g : Nat → BitVec 64}
    (hg : ∀ w < 4, E.vars (37 + w) = g (37 + w)) {x : TE} (ht : TmpIs g x) : UsizeEAt d.dmem
      (b + BitVec.ofNat 64 o) x :=
  ht _ _ fun j hj => by
    rw [addr_add, put_bytes hm hr hc hon j hj]
    show some (byteOf (E.vars (37 + j / 8)) (j % 8)) = _
    rw [hg _ (by omega)]

end

/-! ## The insertion cuts' regions -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List TE} {m0 : MachineData}

/-- A head's regions in its environment. -/
theorem head_regs {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} (hrs : B.rs =
    [fr, (18, 64), (34, 32), (35, 64)]) :
    (B.envAt k g' d).regions[1]? = some (g' 18, 64) ∧ (B.envAt k g' d).regions[2]? = some (g' 34, 32) ∧
      (B.envAt k g' d).regions[3]? = some (g' 35, 64) := by
  have h : ∀ r, (B.envAt k g' d).regions[r]? = (B.rs[r]?).map fun (p : Nat × Nat) => (g' p.1, p.2) :=
    Cut.regions_get B.toCut g'
  refine ⟨?_, ?_, ?_⟩ <;> (rw [h, hrs]; rfl)

/-- A hole's regions in its environment. -/
theorem hole_regs {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} {n2 : Nat}
    (hrs : B.rs = [fr, (18, 64), (35, n2)]) :
    (B.envAt k g' d).regions[1]? = some (g' 18, 64) ∧ (B.envAt k g' d).regions[2]? = some (g' 35, n2) := by
  have h : ∀ r, (B.envAt k g' d).regions[r]? = (B.rs[r]?).map fun (p : Nat × Nat) => (g' p.1, p.2) :=
    Cut.regions_get B.toCut g'
  refine ⟨?_, ?_⟩ <;> (rw [h, hrs]; rfl)

omit [Host] in
/-- A cut's frame in its environment. -/
theorem regs0 [Host] {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} (hB0 : B.rs[0]? = some fr)
    (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48) :
    (B.envAt k g' d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
  have h : (B.envAt k g' d).regions[0]? = (B.rs[0]?).map fun (p : Nat × Nat) => (g' p.1, p.2) :=
    Cut.regions_get B.toCut g' 0
  rw [h, hB0]; simp [fr, h17]

/-- The locals' bound: region 1 16-aligned. -/
theorem bd_loc (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    (hbd : B.bounds = [alignFact 1 16]) (h1 : (B.envAt k g' d).regions[1]? = some (lc m0, 64)) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  obtain ⟨hS0, -, -⟩ := stk hpre hSt
  intro q hq
  rw [hbd, List.mem_singleton] at hq
  subst hq
  exact alignR h1 (lc_align (pre_align hpre.1) (by omega))

/-! ## A left-half leaf that stored `tmp` -/

/-- After the left half's step `i`: the slice, the runtime, the first `i + 1` sorted in the scratch, the right half's
presorted `p0` kept. -/
structure LeftDone (rt : Runtime) (σ : RtState) (xs : List TE) (m0 : MachineData) (i p0 : Nat) (L R : List TE)
    (d : MachineData) : Prop where
  base : Base rt σ d
  v : EAt d (reg m0 .rdi) xs
  ins : InsE (srcL xs) L (i + 1)
  sc : EAt d (el (sp m0) 0) (L.take (i + 1))
  hi : i < hl xs
  hp0 : P0 xs p0
  hp0i : p0 ≤ i + 1
  insR : InsE (srcR xs) R p0
  scR : EAt d (el (sp m0) (hl xs)) (R.take p0)

/-- **To the left half's next element.** -/
theorem left_to_la (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + la.i))
    (hok : edgeOk2 (σLa Sy) A la 1 Sy (frD ++ rest) = true) {a b c : Sym} (hr : toLa Sy a b c = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a)
    (g18 : g 18 = lc m0) {i p0 : Nat} {L R : List TE} (va : a.eval (A.envAt k g st.data) = BitVec.ofNat 64 p0)
    (vb : b.eval (A.envAt k g st.data) = BitVec.ofNat 64 (i + 1))
    (vc : c.eval (A.envAt k g st.data) = BitVec.ofNat 64 (32 * (i + 1)))
    (hD : LeftDone rt σ xs m0 i p0 L R st'.data) (hnx : i + 1 < hl xs) :
    ∃ g', AtP k S xs m0 la (PLa rt σ xs m0) g' st' ∧ g' 32 = BitVec.ofNat 64 (i + 1) := by
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨-, e5⟩ := fixed45 hpre hA
  have h0 := env0 hA hA0 (d := st.data)
  obtain ⟨f31, f32, f33, f34, f35⟩ := gLa (E := A.envAt k g st.data) hr
  rw [va] at f31
  rw [vb] at f32
  rw [vc] at f33
  rw [ev_addS, ev_var, Coarsen.envAt_vars, e5, ev_x32n vb, ← el0 (reg m0 .rdi), el_add, Nat.zero_add] at f34
  rw [ev_addL, ev_addS, ev_spS h0, ev_x32n vb, addr_add, show 32 * (i + 1) + 32 = 64 + 32 * i by omega] at f35
  let g' := gOf (σLa Sy) (A.envAt k g st.data)
  have e17 : g' 17 = g 17 := rfl
  have f18 : g' 18 = lc m0 := g18
  have hsl := srcL_length hpre
  obtain ⟨r1, r2, r3⟩ := head_regs (k := k) (g' := g') (d := st'.data) (B := la) rfl
  rw [f18] at r1
  have f35' : g' 35 = el (sp m0) (0 + (i + 1) - 1) := f35.trans (by rw [el_sp, Nat.zero_add, Nat.add_sub_cancel])
  refine ⟨g', to_cut hA hm hpc hok hA0 rfl hdA rfl e17 hrest
    (fresh_head hpre hSt (hA.kept.trans (hm.kept_ro hA.wf)) rfl rfl (e17.trans (base17 hA)) f18 (i := i + 1)
      (by omega) f34 (o := 64 + 32 * i) (by omega) (by omega) f35)
    (al_la (m0 := m0) (i := i + 1) (by omega) (regs0 rfl (e17.trans (base17 hA))) (e5 : g' 5 = _) f32 f33
      (Env.base_eq r1) ((Env.base_eq r2).trans f34) ((Env.base_eq r3).trans (by rw [f35', Nat.zero_add])))
    (bd_loc hpre hSt rfl r1)
    ⟨hD.base, hD.v, ⟨i + 1, L, by omega, by omega, hD.ins, hD.sc, f32, f33, by rw [Nat.zero_add]; exact f34, f35'⟩,
      ⟨p0, R, hD.hp0, by rw [f32, toNat_small (by omega)]; exact hD.hp0i, f31, hD.insR, hD.scR⟩⟩, f32⟩

/-- At the left half's end: its elements sorted in the scratch. -/
theorem LeftDone.sorted (hpre : Pre rt S σ xs m0) {i p0 : Nat} {L R : List TE} {d : MachineData}
    (hD : LeftDone rt σ xs m0 i p0 L R d) (hend : i + 1 = hl xs) :
    L.Perm (srcL xs) ∧ L.Pairwise LeE ∧ EAt d (sp m0) L := by
  have hsl := srcL_length hpre
  have hI := hD.ins
  rw [hend, ← hsl] at hI
  obtain ⟨hp, hs⟩ := ins_done hI
  have hsc := hD.sc
  rw [hend, el0, List.take_of_length_le (by rw [hI.1, hsl])] at hsc
  exact ⟨hp, hs, hsc⟩

/-- **From the left half's end to the right half's head**, at its presorted `p0`. -/
theorem left_to_ra (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + ra.i))
    (hok : edgeOk2 (σRa Sy) A ra 1 Sy (frD ++ rest) = true) {a c : Sym} (hr : toRa Sy a c vH scH = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a)
    (g18 : g 18 = lc m0) {i p0 : Nat} {L R : List TE} (va : a.eval (A.envAt k g st.data) = BitVec.ofNat 64 p0)
    (vc : c.eval (A.envAt k g st.data) = BitVec.ofNat 64 (32 * p0)) (hD : LeftDone rt σ xs m0 i p0 L R st'.data)
    (hend : i + 1 = hl xs) (hp0 : p0 < xs.length - hl xs) :
    ∃ g', AtP k S xs m0 ra (PRa rt σ xs m0) g' st' := by
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨e4, e5⟩ := fixed45 hpre hA
  have h0 := env0 hA hA0 (d := st.data)
  have h4 : (A.envAt k g st.data).vars 4 = BitVec.ofNat 64 xs.length := e4
  have h5 : (A.envAt k g st.data).vars 5 = reg m0 .rdi := e5
  have hP0 := hD.hp0
  obtain ⟨f32, f33, f41, f42, f34, f35⟩ := gRa (E := A.envAt k g st.data) hr
  rw [va] at f32
  rw [vc] at f33
  rw [ev_vH h5 h4 (by omega)] at f41
  rw [ev_scH h0 h4 (by omega)] at f42
  rw [ev_addS, ev_vH h5 h4 (by omega), ev_x32n va, el_add] at f34
  rw [ev_subL, ev_addS, ev_scH h0 h4 (by omega), ev_x32n va, el_add, el_pred _ (by unfold P0 at hP0; omega)] at f35
  obtain ⟨hLp, hLs, hLsc⟩ := hD.sorted hpre hend
  let g' := gOf (σRa Sy) (A.envAt k g st.data)
  have e17 : g' 17 = g 17 := rfl
  have f18 : g' 18 = lc m0 := g18
  obtain ⟨r1, r2, r3⟩ := head_regs (k := k) (g' := g') (d := st'.data) (B := ra) rfl
  rw [f18] at r1
  refine ⟨g', to_cut hA hm hpc hok hA0 rfl hdA rfl e17 hrest
    (fresh_head hpre hSt (hA.kept.trans (hm.kept_ro hA.wf)) rfl rfl (e17.trans (base17 hA)) f18
      (i := xs.length / 2 + p0) (by omega) f34 (o := 64 + 32 * (xs.length / 2 + p0 - 1)) (by omega) (by omega)
      (by rw [f35, el_sp]))
    (al_ra (m0 := m0) (h := hl xs) (i := p0) (by unfold P0 at hP0; omega)
      (regs0 rfl (e17.trans (base17 hA))) f41 f42 f32 f33 (Env.base_eq r1) ((Env.base_eq r2).trans f34)
      ((Env.base_eq r3).trans f35))
    (bd_loc hpre hSt rfl r1)
    ⟨hD.base, hD.v, ⟨p0, R, by unfold P0 at hP0; omega, by rw [srcR_length]; omega, hD.insR, hD.scR, f32, f33, f34,
      f35⟩, ⟨L, hLp, hLs, hLsc, f41, f42⟩⟩⟩

/-- **Into the merge**: the halves sorted in the scratch, the slice as it was. -/
theorem to_mg (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + mg.i))
    (hok : edgeOk2 (σMg Sy) A mg 1 Sy (frD ++ rest) = true) {rf lb : Sym} (hr : toMg Sy rf lb = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a)
    (g18 : g 18 = lc m0) (hrf : rf.eval (A.envAt k g st.data) = el (sp m0) (hl xs))
    (hlbk : lb.eval (A.envAt k g st.data) + BitVec.ofNat 64 32 = el (sp m0) (hl xs)) (h2 : 2 ≤ xs.length)
    (hb : Base rt σ st'.data) (hv : EAt st'.data (reg m0 .rdi) xs) {L R : List TE} (hLp : L.Perm (srcL xs))
    (hLs : L.Pairwise LeE) (hRp : R.Perm (srcR xs)) (hRs : R.Pairwise LeE) (hsL : EAt st'.data (sp m0) L)
    (hsR : EAt st'.data (el (sp m0) (hl xs)) R) :
    ∃ g', AtP k S xs m0 mg (PMg rt σ xs m0) g' st' := by
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨e4, e5⟩ := fixed45 hpre hA
  have h0 := env0 hA hA0 (d := st.data)
  have h4 : (A.envAt k g st.data).vars 4 = BitVec.ofNat 64 xs.length := e4
  obtain ⟨f43, f44, f45, f46, f47, f48, f49⟩ := gMg (E := A.envAt k g st.data) hr
  have hLl : L.length = hl xs := by rw [hLp.length_eq, srcL_length hpre]
  have hRl : R.length = xs.length - hl xs := by rw [hRp.length_eq, srcR_length]
  rw [hrf] at f44
  rw [ev_sc h0] at f43
  rw [ev_addL, ev_addS, ev_spS h0, ev_x32n (by rw [ev_var]; exact h4)] at f46
  rw [ev_addF, ev_addS, ev_var, Coarsen.envAt_vars, e5, ev_x32n (by rw [ev_var]; exact h4), BitVec.add_comm,
    el_pred _ (by omega)] at f48
  rw [ev_hS h4 (by omega)] at f49
  rw [Coarsen.envAt_vars, e5] at f47
  set g' := gOf (σMg Sy) (A.envAt k g st.data) with hg'
  have k46 : g' 46 + BitVec.ofNat 64 32 = el (sp m0) (hl xs + (xs.length - hl xs)) := by
    rw [f46, el_sp, addr_add, addr_add, Nat.add_sub_cancel' (by omega)]; congr 2; omega
  have k45 : g' 45 + BitVec.ofNat 64 32 = el (sp m0) (hl xs) := by rw [f45]; exact hlbk
  have e17 : g' 17 = g 17 := rfl
  have f18 : g' 18 = lc m0 := g18
  have hfr := fresh_mg (m0 := m0) (B := mg) (g' := g') (d := st'.data) hpre hSt
    (hA.kept.trans (hm.kept_ro hA.wf)) rfl rfl rfl (e17.trans (base17 hA)) f18 (a1 := 0) (a2 := hl xs)
    (a3 := hl xs - 1) (a4 := xs.length - 1) (by omega) (by omega) (by omega) (by omega) (by rw [f43, el0])
    f44 (pred_of (by omega) k45) (by rw [pred_of (by omega) k46, Nat.add_sub_cancel' (by omega)])
    (k1 := 0) (k2 := xs.length - 1) (by omega) (by omega) (by omega) (by rw [f47, el0]) f48
  have hR : ∀ r, (mg.envAt k g' st'.data).regions[r]? = (mg.rs[r]?).map fun (p : Nat × Nat) => (g' p.1, p.2) :=
    Cut.regions_get mg.toCut g'
  have hal : ∀ q ∈ mg.aliases, q.1.eval (mg.envAt k g' st'.data) =
      (mg.envAt k g' st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    simp only [mg, List.mem_append] at hq
    rcases hq with hq | hq
    · exact al_locA (regs0 rfl (e17.trans (base17 hA)))
        (Env.base_eq (by rw [hR]; show some (g' 18, 64) = _; rw [f18])) q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact al_var (by rw [hR]; rfl)
  refine ⟨g', to_cut hA hm hpc hok hA0 rfl hdA rfl e17 hrest hfr hal (fun q hq => by cases hq)
    ⟨hb, L ++ R, 0, 0, 0, hl xs, xs.length - hl xs, xs, ?_, by omega, ?_,
      f43.trans (el0 _).symm, f44.trans (by rw [Nat.add_zero]), k45, k46, f47.trans (el0 _).symm,
      f48.trans (by rw [Nat.sub_zero]), f49.trans (by rw [Nat.sub_zero])⟩⟩
  · -- the halves
    have hW : (L ++ R).take (hl xs) = L ∧ (L ++ R).drop (hl xs) = R :=
      ⟨List.take_left' hLl, List.drop_left' hLl⟩
    exact ⟨by rw [List.length_append, hLl, hRl]; omega, by rw [hW.1]; exact hLp, by rw [hW.1]; exact hLs,
      by rw [hW.2]; exact hRp, by rw [hW.2]; exact hRs, eat_append hsL (by rw [hLl]; exact hsR)⟩
  · -- no step yet
    have hn : (L ++ R).length = xs.length := by rw [List.length_append, hLl, hRl]; omega
    have hmT : (mT ueKey.key (L ++ R) (hl xs)).length = xs.length := by
      rw [mT, List.length_merge, lT_length, rT_length, hn]; omega
    refine ⟨by omega, by omega, by omega, Nat.le_refl _, ?_, ?_, rfl, rfl, ?_, hv⟩
    · rw [List.drop_zero, List.drop_zero, List.drop_zero, mT, hn]
    · rw [Nat.sub_zero, List.take_of_length_le (by omega), mT, hn,
        List.take_of_length_le (by rw [lT_length]), List.take_of_length_le (by rw [rT_length])]
    · rw [Nat.sub_zero, List.drop_of_length_le (by omega), List.drop_of_length_le (by rw [out, List.length_map]; omega)]

/-- A hole at `p - 1` in the left half's step `i`: the slice, the runtime, the scratch's first `i + 1` the hole's,
`tmp` below `L[p - 1 .. i)`, the right half's presorted `p0` kept. -/
structure LeftHole (rt : Runtime) (σ : RtState) (xs : List TE) (m0 : MachineData) (i p p0 : Nat) (L R : List TE)
    (d : MachineData) : Prop where
  base : Base rt σ d
  v : EAt d (reg m0 .rdi) xs
  ins : InsE (srcL xs) L i
  hi1 : 1 ≤ i
  hi : i < hl xs
  hp1 : 1 ≤ p
  hpi : p ≤ i
  sc : EAt d (el (sp m0) 0) ((holeAt L (p - 1) i (L.getD (p - 1) default)).take (i + 1))
  lt : ∀ r, p - 1 ≤ r → r < i → (L.getD i default).1 < (L.getD r default).1
  hp0 : P0 xs p0
  hp0i : p0 ≤ i
  insR : InsE (srcR xs) R p0
  scR : EAt d (el (sp m0) (hl xs)) (R.take p0)

/-- **Into the left half's inner loop or its hole at `0`**, the hole at `p - 1`: the ghosts the edge sets. -/
theorem left_to_hole (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    {rest : List (Nat × Nat × Nat)} {σ' : List (Nat × Sym)} (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr)
    (hdA : A.dirty = frD) (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σ' A B 1 Sy (frD ++ rest) = true) {n2 : Nat} (hrs : B.rs = [fr, (18, 64), (35, n2)])
    (hborn : B.born = [1, 2]) (hdB : B.dirty = frD) (hbd : B.bounds = [alignFact 1 16])
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a)
    {i p p0 : Nat} {L R : List TE} (hD : LeftHole rt σ xs m0 i p p0 L R st'.data)
    (f17 : gOf σ' (A.envAt k g st.data) 17 = g 17) (f18 : gOf σ' (A.envAt k g st.data) 18 = lc m0)
    (f31 : gOf σ' (A.envAt k g st.data) 31 = BitVec.ofNat 64 p0)
    (f32 : gOf σ' (A.envAt k g st.data) 32 = BitVec.ofNat 64 i)
    (f33 : gOf σ' (A.envAt k g st.data) 33 = BitVec.ofNat 64 (32 * i))
    (f37 : gOf σ' (A.envAt k g st.data) 37 = BitVec.ofNat 64 (L.getD i default).1)
    (ftmp : TmpIs (gOf σ' (A.envAt k g st.data)) (L.getD i default))
    (f35 : gOf σ' (A.envAt k g st.data) 35 = el (sp m0) (0 + (p - 2)))
    (f36 : p ≠ 1 → gOf σ' (A.envAt k g st.data) 36 = BitVec.ofNat 64 (32 * p)) (hn2 : 0 < n2)
    (hpn : 64 + 32 * (p - 2) + n2 ≤ 1608)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : ∀ g', (Base rt σ st'.data ∧ EAt st'.data (reg m0 .rdi) xs ∧ Hole m0 0 (srcL xs) g' st'.data p ∧
      LeftX xs m0 g' st'.data) → P' g' st'.data) :
    AtP k S xs m0 B P' (gOf σ' (A.envAt k g st.data)) st' := by
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  have hsl := srcL_length hpre
  set g' := gOf σ' (A.envAt k g st.data) with hg'
  obtain ⟨r1, -⟩ := hole_regs (k := k) (g' := g') (d := st'.data) hrs
  rw [f18] at r1
  have hi := hD.hi
  have hpi := hD.hpi
  refine to_cut hA hm hpc hok hA0 (by rw [hrs]; rfl) hdA hdB f17 hrest
    (fresh_hole hpre hSt (hA.kept.trans (hm.kept_ro hA.wf)) hrs hborn (f17.trans (base17 hA)) f18 hn2
      (o := 64 + 32 * (p - 2)) (by omega) hpn (f35.trans (by rw [el_sp, Nat.zero_add]))) hal (bd_loc hpre hSt hbd r1)
    (hP _ ⟨hD.base, hD.v, ⟨i, L, hD.hi1, by omega, hD.ins, hD.hp1, hD.hpi, hD.sc, f32, f33, f37, ftmp, f35, f36,
      hD.lt⟩, ⟨p0, R, hD.hp0, by
        have e := f32; rw [hg'] at e; rw [e, toNat_small (by omega)]; exact hD.hp0i, f31, hD.insR, hD.scR⟩⟩)

/-! ## A right-half leaf -/

/-- After the right half's step `i`: the slice, the runtime, the first `i + 1` sorted in the scratch's right half,
the left half sorted. -/
structure RightDone (rt : Runtime) (σ : RtState) (xs : List TE) (m0 : MachineData) (i : Nat) (L SL : List TE)
    (d : MachineData) : Prop where
  base : Base rt σ d
  v : EAt d (reg m0 .rdi) xs
  ins : InsE (srcR xs) L (i + 1)
  sc : EAt d (el (sp m0) (hl xs)) (L.take (i + 1))
  hi : i < xs.length - hl xs
  slp : SL.Perm (srcL xs)
  sls : SL.Pairwise LeE
  sl : EAt d (sp m0) SL

/-- **To the right half's next element.** -/
theorem right_to_ra (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + ra.i))
    (hok : edgeOk2 (σRa Sy) A ra 1 Sy (frD ++ rest) = true)
    (hr : toRa Sy (addL (.var 32) 1) (addF 32 (.var 33)) (.var 41) (.var 42) = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a)
    (g18 : g 18 = lc m0) {i : Nat} {L SL : List TE} (g32 : g 32 = BitVec.ofNat 64 i)
    (g33 : g 33 = BitVec.ofNat 64 (32 * i)) (g41 : g 41 = el (reg m0 .rdi) (hl xs)) (g42 : g 42 = el (sp m0) (hl xs))
    (hD : RightDone rt σ xs m0 i L SL st'.data) (hnx : i + 1 < xs.length - hl xs) :
    ∃ g', AtP k S xs m0 ra (PRa rt σ xs m0) g' st' ∧ g' 32 = BitVec.ofNat 64 (i + 1) := by
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  have h0 := env0 hA hA0 (d := st.data)
  obtain ⟨f32, f33, f41, f42, f34, f35⟩ := gRa (E := A.envAt k g st.data) hr
  have v32 : (addL (.var 32) 1).eval (A.envAt k g st.data) = BitVec.ofNat 64 (i + 1) := by
    rw [ev_addL, ev_var, Coarsen.envAt_vars, g32, ofNat_add1]
  have v41 : (Sym.var 41).eval (A.envAt k g st.data) = el (reg m0 .rdi) (hl xs) := g41
  have v42 : (Sym.var 42).eval (A.envAt k g st.data) = el (sp m0) (hl xs) := g42
  rw [v32] at f32
  rw [v41] at f41
  rw [v42] at f42
  rw [ev_addF, ev_var, Coarsen.envAt_vars, g33, ofNat_32add] at f33
  rw [ev_addS, v41, ev_x32n v32, el_add] at f34
  rw [ev_subL, ev_addS, v42, ev_x32n v32, el_add, el_pred _ (by omega)] at f35
  set g' := gOf (σRa Sy) (A.envAt k g st.data) with hg'
  have e17 : g' 17 = g 17 := rfl
  have f18 : g' 18 = lc m0 := g18
  obtain ⟨r1, r2, r3⟩ := head_regs (k := k) (g' := g') (d := st'.data) (B := ra) rfl
  rw [f18] at r1
  refine ⟨g', to_cut hA hm hpc hok hA0 rfl hdA rfl e17 hrest
    (fresh_head hpre hSt (hA.kept.trans (hm.kept_ro hA.wf)) rfl rfl (e17.trans (base17 hA)) f18
      (i := hl xs + (i + 1)) (by omega) f34 (o := 64 + 32 * (hl xs + (i + 1) - 1)) (by omega) (by omega)
      (f35.trans (el_sp _ _)))
    (al_ra (m0 := m0) (h := hl xs) (i := i + 1) (by omega) (regs0 rfl (e17.trans (base17 hA))) f41 f42 f32 f33
      (Env.base_eq r1) ((Env.base_eq r2).trans f34) ((Env.base_eq r3).trans f35))
    (bd_loc hpre hSt rfl r1)
    ⟨hD.base, hD.v, ⟨i + 1, L, by omega, by rw [srcR_length]; omega, hD.ins, hD.sc, f32, f33, f34, f35⟩,
      ⟨SL, hD.slp, hD.sls, hD.sl, f41, f42⟩⟩, f32⟩

omit [Host] in
/-- At the right half's end: its elements sorted in the scratch. -/
theorem RightDone.sorted {i : Nat} {L SL : List TE} {d : MachineData} (hD : RightDone rt σ xs m0 i L SL d)
    (hend : i + 1 = xs.length - hl xs) : L.Perm (srcR xs) ∧ L.Pairwise LeE ∧ EAt d (el (sp m0) (hl xs)) L := by
  have hI := hD.ins
  rw [hend, ← srcR_length] at hI
  obtain ⟨hp, hs⟩ := ins_done hI
  have hsc := hD.sc
  rw [hend, ← srcR_length, List.take_of_length_le (by rw [hI.1])] at hsc
  exact ⟨hp, hs, hsc⟩

/-- A hole at `p - 1` in the right half's step `i`. -/
structure RightHole (rt : Runtime) (σ : RtState) (xs : List TE) (m0 : MachineData) (i p : Nat) (L SL : List TE)
    (d : MachineData) : Prop where
  base : Base rt σ d
  v : EAt d (reg m0 .rdi) xs
  ins : InsE (srcR xs) L i
  hi1 : 1 ≤ i
  hi : i < xs.length - hl xs
  hp1 : 1 ≤ p
  hpi : p ≤ i
  sc : EAt d (el (sp m0) (hl xs)) ((holeAt L (p - 1) i (L.getD (p - 1) default)).take (i + 1))
  lt : ∀ r, p - 1 ≤ r → r < i → (L.getD i default).1 < (L.getD r default).1
  slp : SL.Perm (srcL xs)
  sls : SL.Pairwise LeE
  sl : EAt d (sp m0) SL

/-- **Into the right half's inner loop or its hole at `0`**, the hole at `p - 1`: the ghosts the edge sets. -/
theorem right_to_hole (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    {rest : List (Nat × Nat × Nat)} {σ' : List (Nat × Sym)} (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr)
    (hdA : A.dirty = frD) (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σ' A B 1 Sy (frD ++ rest) = true) {n2 : Nat} (hrs : B.rs = [fr, (18, 64), (35, n2)])
    (hborn : B.born = [1, 2]) (hdB : B.dirty = frD) (hbd : B.bounds = [alignFact 1 16])
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a)
    {i p : Nat} {L SL : List TE} (hD : RightHole rt σ xs m0 i p L SL st'.data)
    (f17 : gOf σ' (A.envAt k g st.data) 17 = g 17) (f18 : gOf σ' (A.envAt k g st.data) 18 = lc m0)
    (f32 : gOf σ' (A.envAt k g st.data) 32 = BitVec.ofNat 64 i)
    (f33 : gOf σ' (A.envAt k g st.data) 33 = BitVec.ofNat 64 (32 * i))
    (f41 : gOf σ' (A.envAt k g st.data) 41 = el (reg m0 .rdi) (hl xs))
    (f42 : gOf σ' (A.envAt k g st.data) 42 = el (sp m0) (hl xs))
    (f37 : gOf σ' (A.envAt k g st.data) 37 = BitVec.ofNat 64 (L.getD i default).1)
    (ftmp : TmpIs (gOf σ' (A.envAt k g st.data)) (L.getD i default))
    (f35 : gOf σ' (A.envAt k g st.data) 35 = el (sp m0) (hl xs + (p - 2)))
    (f36 : p ≠ 1 → gOf σ' (A.envAt k g st.data) 36 = BitVec.ofNat 64 (32 * p)) (hn2 : 0 < n2)
    (hpn : 64 + 32 * (hl xs + (p - 2)) + n2 ≤ 1608)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : ∀ g', (Base rt σ st'.data ∧ EAt st'.data (reg m0 .rdi) xs ∧ Hole m0 (hl xs) (srcR xs) g' st'.data p ∧
      RightX xs m0 g' st'.data) → P' g' st'.data) :
    AtP k S xs m0 B P' (gOf σ' (A.envAt k g st.data)) st' := by
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  set g' := gOf σ' (A.envAt k g st.data) with hg'
  obtain ⟨r1, -⟩ := hole_regs (k := k) (g' := g') (d := st'.data) hrs
  rw [f18] at r1
  have hi := hD.hi
  have hpi := hD.hpi
  refine to_cut hA hm hpc hok hA0 (by rw [hrs]; rfl) hdA hdB f17 hrest
    (fresh_hole hpre hSt (hA.kept.trans (hm.kept_ro hA.wf)) hrs hborn (f17.trans (base17 hA)) f18 hn2
      (o := 64 + 32 * (hl xs + (p - 2))) (by omega) hpn (f35.trans (el_sp _ _))) hal (bd_loc hpre hSt hbd r1)
    (hP _ ⟨hD.base, hD.v, ⟨i, L, hD.hi1, by rw [srcR_length]; exact hD.hi, hD.ins, hD.hp1, hD.hpi, hD.sc, f32, f33,
      f37, ftmp, f35, f36, hD.lt⟩, ⟨SL, hD.slp, hD.sls, hD.sl, f41, f42⟩⟩)

end

end

end ProverAsm.Bus.X64.Sort.SmallE
