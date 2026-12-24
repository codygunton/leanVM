module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.SortMove
public import ProverAsm.Bus.X64.Sort.Kit
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Coll.SortCuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# `Program::new`'s sort (`SortStep`)

From `srt`: below two entries to `psh`; from 21, `driftsort_main` (`DriftsortBcSpec`); from 2 to
20, the insertion sort's outer loop (`ss`), each entry taken out (`si`, `si2`) and put back at
its place (`sw`). The buffer ends a permutation of the entries (`PPsh`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wSrt := run code jt cuts srt.i srt.S

sym_walk wSs := run code jt cuts ss.i ss.S

sym_walk wSi := run code jt cuts si.i si.S

sym_walk wSi2 := run code jt cuts si2.i si2.S

sym_walk wSw := run code jt cuts sw.i sw.S

sym_walk wDa := run code jt cuts da.i da.S


section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

open ProverAsm.Bus.X64.Sort (ev_ult ev_eq ev_not ev_lit end_cond)
open ProverX64V3Clmul.Shim.ProgramNew.Chunk (rtIn_iff)
open ProverAsm.Bus.X64.Coarsen (add64 load_usize)

/-- The ghosts `σ` does not give, after an edge. -/
theorem gn {σ : List (Nat × Sym)} {E : Env} {j : Nat} (h : σ.lookup j = none) : gOf σ E j = E.vars j :=
  gOf_none h

/-- **An alias `x + y`** of region `11` of a cut: its base ghost `bg` plus `o`. -/
theorem alias_add {c : Cut2} {k : Nat} {g' : Nat → BitVec 64} {d : MachineData} {j1 j2 bg sz : Nat}
    {o : Int} (hrs : c.rs[11]? = some (bg, sz)) (h : g' j1 + g' j2 = g' bg + BitVec.ofInt 64 o) :
    (Sym.bin .add .W64 (.var j1) (.var j2)).eval (c.envAt k g' d) =
      (c.envAt k g' d).base 11 + BitVec.ofInt 64 o := by
  rw [Env.base_eq (n := sz) (by show (c.regions g')[11]? = _; rw [Cut.regions_get, hrs]; rfl)]
  show BinOp.apply .add .W64 (g' j1) (g' j2) = _
  rw [add64]; exact h

/-- **An alias `x`** of region `11` of a cut: its base ghost `bg` plus `o`. -/
theorem alias_var {c : Cut2} {k : Nat} {g' : Nat → BitVec 64} {d : MachineData} {j bg sz : Nat}
    {o : Int} (hrs : c.rs[11]? = some (bg, sz)) (h : g' j = g' bg + BitVec.ofInt 64 o) :
    (Sym.var j).eval (c.envAt k g' d) = (c.envAt k g' d).base 11 + BitVec.ofInt 64 o := by
  rw [Env.base_eq (n := sz) (by show (c.regions g')[11]? = _; rw [Cut.regions_get, hrs]; rfl)]
  exact h

omit [Host] in
/-- `SOk` reads only its ghosts. -/
theorem sok_congr {s : Ent} {g g' : Nat → BitVec 64} (h : SOk s g)
    (hg : ∀ j ∈ [96, 98, 99, 100], g' j = g j) : SOk s g' := by
  obtain ⟨h96, h98, h99, h100, hr⟩ := h
  exact ⟨by rw [hg 96 (by decide)]; exact h96, by rw [hg 98 (by decide)]; exact h98,
    by rw [hg 99 (by decide)]; exact h99, by rw [hg 100 (by decide)]; exact h100, hr⟩

omit [Host] in
/-- `LoopG` reads only its ghosts. -/
theorem loopG_congr {i L : Nat} {g g' : Nat → BitVec 64} (h : LoopG i L g)
    (hg : ∀ j ∈ [73, 92, 93], g' j = g j) : LoopG i L g' := by
  obtain ⟨h2, h20, hi, h92, h93⟩ := h
  exact ⟨h2, h20, hi, by rw [hg 92 (by decide), hg 73 (by decide)]; exact h92,
    by rw [hg 93 (by decide)]; exact h93⟩

omit [Host] in
/-- Two words of small values: equal exactly when the values are. -/
theorem ofNat_eq_iff {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 c ↔ a = c := by
  have := addr_eq_iff (B := 0) ha hc
  simpa using this

/-- **The outer loop's end test** at `ss`: region `11` at entry `i`, its end `64` on. -/
theorem end_ptr {E : Env} {B : BitVec 64} {i L : Nat}
    (h11 : E.regions[11]? = some (B + BitVec.ofNat 64 (32 * i), 64))
    (h92 : E.vars 92 = B + BitVec.ofNat 64 (32 * L)) (hL : 32 * L < 2 ^ 64) (hi : i + 1 < L) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.ptr 11 0) (.lit 64)) (.var 92)).eval E =
      decide (i + 2 = L) := by
  rw [ev_eq]
  have he : (Sym.bin .add .W64 (.ptr 11 0) (.lit 64)).eval E = B + BitVec.ofNat 64 (32 * (i + 2)) := by
    show BinOp.apply .add .W64 (E.base 11 + BitVec.ofInt 64 ((0 : Nat) : Int)) (BitVec.ofNat 64 64) = _
    rw [add64, Env.base_eq h11, add_int, Repr.addr_add]
    congr 2
  rw [he, show (Sym.var 92).eval E = E.vars 92 from rfl, h92]
  by_cases h : i + 2 = L
  · subst h; simp
  · rw [decide_eq_false h, decide_eq_false]
    rw [addr_eq_iff (by omega) hL]
    omega

/-- **From `ss`**: the entry `i + 1` in place (the next `ss`, or `psh` at the end), or taken out
(`si`). -/
theorem ss_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj i : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S ss (PSs rt r cj i) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ r.In S psh (PPsh rt r cj) st' ∨
      r.In S ss (PSs rt r cj (i + 1)) st' ∨ r.In S si (PSi rt r cj i (i + 1)) st') st := by
  obtain ⟨es, ys, hs, hp, ⟨h2, h20, hi, h92, h93⟩, h91⟩ := hA.p
  have hs0 := hs
  obtain ⟨-, he, hl, h77, hL, hmap, hnw⟩ := hs0
  have hb11 : (ss.envAt r.k g st.data).regions[11]? =
      some (g 73 + BitVec.ofNat 64 (32 * i), 64) := by
    show (ss.regions g)[11]? = _
    rw [Cut.regions_get, show ss.rs[11]? = some (91, 64) from rfl, Option.map_some, h91]
  have hend := end_ptr (E := ss.envAt r.k g st.data) hb11 h92 (by omega) hi
  have hst := fun {Sl : SState} {d' : MachineData} (hm : Match (ss.envAt r.k g st.data) Sl d')
      (hw : writesWithin Sl [(0, 0, fsz)] = true) =>
    sortG_stack hr hs (hm.sameOutside_within hA.wf hw)
      (hm.kept_ro hA.wf) hm.df fun a ha => lim0_scratch hr.2 hS hA rfl ha
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wSs ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the end
    simp only [CondsOk, AllOf] at hc
    have hiL : i + 2 = es.length := by
      have := hc.1; rw [hend] at this; exact of_decide_eq_true this
    refine .done _ (.inl ⟨_, next_nob (B := psh) hr hS hA (by decide +kernel) hm hpc (σ := [])
      (lim := [(0, 0, fsz)]) (by decide +kernel) rfl (by decide) rfl rfl
      (l1 := ss.dirty ++ [(0, 0, fsz)]) (l2 := []) (List.append_nil _).symm (by decide +kernel)
      rfl ⟨ys, vecG_of_sortG (sortG_ghosts (fun j hj => gn (by revert j; decide)) (hst hm (by decide +kernel))) hp⟩⟩)
  · -- the next entry
    simp only [CondsOk, AllOf] at hc
    have hiL : i + 2 ≠ es.length := by
      have := hc.1; rw [hend] at this; exact of_decide_eq_false this
    have g91 : gOf [(91, .ptr 11 32), (93, .bin .add .W64 (.lit 32) (.var 93))]
        (ss.envAt r.k g st.data) 91 = g 73 + BitVec.ofNat 64 (32 * (i + 1)) := by
      rw [gOf_some (j := 91) rfl]
      show (ss.envAt r.k g st.data).base 11 + BitVec.ofInt 64 ((32 : Nat) : Int) = _
      rw [Env.base_eq hb11, add_int]
      congr 2
    refine .done _ (.inr (.inl ⟨_, next_buf (B := ss) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc (σ := [(91, .ptr 11 32), (93, .bin .add .W64 (.lit 32) (.var 93))])
      (lim := [(0, 0, fsz)]) (by decide +kernel) (by decide) rfl (by decide) rfl
      (l1 := ss.dirty ++ [(0, 0, fsz)]) (l2 := []) (List.append_nil _).symm (by decide +kernel)
      rfl hs (o := 32 * (i + 1)) (n := 64) (by omega) (by decide)
      (by show some (_, 64) = _; rw [g91]) (fun q hq => by cases hq) ?_⟩))
    refine ⟨es, ys, sortG_ghosts (fun j hj => gn (by revert j; decide)) (hst hm (by decide +kernel)), hp,
      ⟨h2, h20, by omega, by rw [gn (j := 92) rfl, gn (j := 73) rfl]; exact h92, ?_⟩, by rw [g91, gn (j := 73) rfl]; rfl⟩
    rw [gOf_some (j := 93) rfl]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 93) = _
    rw [add64, h93, ← BitVec.ofNat_add]
    congr 1
    omega
  · -- entry `i + 1` taken out
    simp only [CondsOk, AllOf] at hc
    have hi1 : i + 1 < ys.length := by omega
    obtain ⟨u0, u8, u16, u24, hle, hlt⟩ := he (i + 1) hi1
    have hld : ∀ o v, UsizeAt st.data.dmem (off (elemAddr (g 73).toNat 32 (i + 1)) o) v →
        (ss.envAt r.k g st.data).load 11 (32 + o) 8 = BitVec.ofNat 64 v := fun o v h =>
      load_usize hb11 (by rw [entry_off]; exact h)
    have u0' : UsizeAt st.data.dmem (off (elemAddr (g 73).toNat 32 (i + 1)) 0) ys[i + 1].1 := by
      rw [off, BitVec.add_zero]; exact u0
    let σ : List (Nat × Sym) := [(94, .var 91), (95, .var 93), (96, .load 11 56 8),
      (97, .ptr 11 32), (98, .load 11 32 8), (99, .load 11 40 8), (100, .load 11 48 8)]
    have g97 : gOf σ (ss.envAt r.k g st.data) 97 = g 73 + BitVec.ofNat 64 (32 * (i + 1)) := by
      rw [gOf_some (j := 97) rfl]
      show (ss.envAt r.k g st.data).base 11 + BitVec.ofInt 64 ((32 : Nat) : Int) = _
      rw [Env.base_eq hb11, add_int]
      congr 2
    have g94 : gOf σ (ss.envAt r.k g st.data) 94 = g 73 + BitVec.ofNat 64 (32 * i) := by
      rw [gOf_some (j := 94) rfl]; exact h91
    refine .done _ (.inr (.inr ⟨_, next_buf (B := si) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc (σ := σ) (lim := [(0, 0, fsz)]) (by decide +kernel) (by decide)
      rfl (by decide) rfl (l1 := ss.dirty ++ [(0, 0, fsz)]) (l2 := []) (List.append_nil _).symm
      (by decide +kernel) rfl hs (o := 32 * i) (n := 64) (by omega) (by decide)
      (by show some (_, 64) = _; rw [g94]) ?_ ?_⟩))
    · intro q hq
      rw [show si.aliases = [(.bin .add .W64 (.var 73) (.var 95), 11, 32)] from rfl,
        List.mem_singleton] at hq
      subst hq
      refine alias_add (bg := 94) rfl ?_
      rw [gn (j := 73) rfl, gOf_some (j := 95) rfl, g94]
      show g 73 + g 93 = _
      rw [h93, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, Repr.addr_add]
      congr 2
    · refine ⟨es, ys, ys[i + 1], sortG_ghosts (fun j hj => gn (by revert j; decide)) (hst hm (by decide +kernel)),
        by rw [List.set_getElem_self]; exact hp, ⟨?_, ?_, ?_, ?_, u0.1, u16.1, hle, hlt⟩,
        ⟨h2, h20, hi, by rw [gn (j := 92) rfl, gn (j := 73) rfl]; exact h92, by rw [gn (j := 93) rfl]; exact h93⟩,
        by omega, le_rfl, by rw [gOf_some (j := 95) rfl]; exact h93,
        by rw [g94, gn (j := 73) rfl]; congr 2, by rw [g97, gn (j := 73) rfl]; rfl⟩
      · rw [gOf_some (j := 96) rfl]; exact hld 24 _ u24
      · rw [gOf_some (j := 98) rfl]; exact hld 0 _ u0'
      · rw [gOf_some (j := 99) rfl]; exact hld 8 _ u8
      · rw [gOf_some (j := 100) rfl]; exact hld 16 _ u16


/-- **From `si`, the hole at `h`**: entry `h - 1` copied up, the hole at `h - 1`: at the
buffer's start (`sw`), or `si2`. -/
theorem si_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj i h : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S si (PSi rt r cj i h) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ r.In S sw (PSw rt r cj i (h - 1)) st' ∨
      r.In S si2 (PSi2 rt r cj i h) st') st := by
  obtain ⟨es, ys, s, hs, hp, hsok, hlg, h1h, hhi, h95, h94, h97⟩ := hA.p
  have hlg0 := hlg
  obtain ⟨h2, h20, hi, h92, h93⟩ := hlg0
  have hs0 := hs
  obtain ⟨-, he, hl, h77, hL, hmap, hnw⟩ := hs0
  have hhl : h < ys.length := by omega
  have h11 : (si.regions g)[11]? = some (g 73 + BitVec.ofNat 64 (32 * (h - 1)), 64) := by
    rw [Cut.regions_get, show si.rs[11]? = some (94, 64) from rfl, Option.map_some, h94]
  have hb11 : (si.envAt r.k g st.data).regions[11]? = some (g 73 + BitVec.ofNat 64 (32 * (h - 1)), 64) :=
    h11
  -- the leaf's memory: entry `h - 1` copied to `h`, the others kept
  have hmem : ∀ {Sl : SState} {d' : MachineData}, Match (si.envAt r.k g st.data) Sl d' →
      writesWithin Sl [(0, 0, fsz), (11, 32, 64)] = true →
      (∀ q < 4, ∀ t < 8, findWrite 11 (32 + 8 * q + t) Sl.mem = some (.load 11 (0 + 8 * q) 8, t)) →
      SortG rt r cj es (ys.set h ys[h - 1]) g d' := by
    intro Sl d' hm hw hcw
    have hsame := hm.sameOutside_within hA.wf hw
    have hcp := copy32 hm hb11 (fun j hj => hA.wf.mapped 11 _ 64 hb11 j hj) (by decide) (by decide) hcw
    refine sortG_buf hr hs (by omega) hsame (hm.kept_ro hA.wf) hm.df
      (lim_sort hr hS hA rfl hnw h11 (by omega) (by decide) fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact .inl rfl
        · exact .inr ⟨rfl, by decide⟩)
      (elems_set he (fun i' hi' hne => sort_keep hr hS hA rfl hs hsame h11 (by omega) (by decide)
        (by omega) fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact .inl rfl
          · exact .inr ⟨rfl, by simp only; omega⟩) ?_) (by rw [List.length_set, hl])
    refine elemAt_move (he (h - 1) (by omega)) fun t ht => ?_
    have e1 := entry_eq (B := g 73) (b := g 73 + BitVec.ofNat 64 (32 * (h - 1))) (e0 := h - 1)
      (k := 1) (t := t) rfl
    have e0 := entry_eq (B := g 73) (b := g 73 + BitVec.ofNat 64 (32 * (h - 1))) (e0 := h - 1)
      (k := 0) (t := t) rfl
    rw [Nat.sub_add_cancel h1h, Nat.mul_one] at e1
    rw [Nat.add_zero, Nat.mul_zero, Nat.zero_add] at e0
    rw [← e1, ← e0, hcp t ht, Nat.zero_add]
    rfl
  have hcond : (SBool.cmp .eq .W64 (.var 95) (.lit 32)).eval (si.envAt r.k g st.data) =
      decide (h = 1) := by
    rw [ev_eq]
    show decide (g 95 = BitVec.ofNat 64 32) = _
    rw [h95]
    by_cases hh : h = 1
    · subst hh; simp
    · rw [decide_eq_false hh, decide_eq_false]
      rw [ofNat_eq_iff (by omega) (by decide)]
      omega
  have hpm : ((ys.set h ys[h - 1]).set (h - 1) s).Perm es := (hole_perm h1h hhl s).trans hp
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wSi ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the hole at the start
    simp only [CondsOk, AllOf] at hc
    have hh1 : h = 1 := by have := hc.1; rw [hcond] at this; exact of_decide_eq_true this
    subst hh1
    let σ : List (Nat × Sym) := [(101, .var 73), (102, .bin .add .W64 (.var 73) (.var 95))]
    have g101 : gOf σ (si.envAt r.k g st.data) 101 = g 73 := by rw [gOf_some (j := 101) rfl]; rfl
    have g102 : gOf σ (si.envAt r.k g st.data) 102 = g 73 + BitVec.ofNat 64 32 := by
      rw [gOf_some (j := 102) rfl]
      show BinOp.apply .add .W64 (g 73) (g 95) = _
      rw [add64, h95]
    refine .done _ (.inl ⟨_, next_buf (B := sw) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc (σ := σ) (lim := [(0, 0, fsz), (11, 32, 64)]) (by decide +kernel)
      (by decide) rfl (by decide) rfl (l1 := si.dirty ++ [(0, 0, fsz)]) (l2 := [(11, 32, 64)])
      (List.append_assoc si.dirty [(0, 0, fsz)] [(11, 32, 64)]).symm (by decide +kernel) (by decide +kernel) hs (o := 0) (n := 32)
      (by omega) (by decide) (by show some (_, 32) = _; rw [g101, BitVec.add_zero]) ?_ ?_⟩)
    · intro q hq
      rw [show sw.aliases = [(.var 102, 11, 32)] from rfl, List.mem_singleton] at hq
      subst hq
      exact alias_var (bg := 101) rfl (by rw [g102, g101]; rfl)
    · refine ⟨es, _, s, sortG_ghosts (fun j hj => gn (by revert j; decide))
        (hmem hm (by decide +kernel) (by decide +kernel)), hpm,
        sok_congr hsok fun j hj => gn (by revert j; decide),
        loopG_congr hlg fun j hj => gn (by revert j; decide), by omega,
        by rw [g101, gn (j := 73) rfl]; simp, by rw [g102, g101],
        by rw [gn (j := 97) rfl, gn (j := 73) rfl]; exact h97⟩
  · -- the hole further up: `si2`
    simp only [CondsOk, AllOf] at hc
    have hh1 : h ≠ 1 := by have := hc.1; rw [hcond] at this; exact of_decide_eq_false this
    let σ : List (Nat × Sym) := [(103, .ptr 11 (-32))]
    have g103 : gOf σ (si.envAt r.k g st.data) 103 = g 73 + BitVec.ofNat 64 (32 * (h - 2)) := by
      rw [gOf_some (j := 103) rfl]
      show (si.envAt r.k g st.data).base 11 + BitVec.ofInt 64 (-32) = _
      rw [Env.base_eq hb11, sub32_int _ (by omega), show h - 1 - 1 = h - 2 by omega]
    refine .done _ (.inr ⟨_, next_buf (B := si2) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc (σ := σ) (lim := [(0, 0, fsz), (11, 32, 64)]) (by decide +kernel)
      (by decide) rfl (by decide) rfl (l1 := si.dirty ++ [(0, 0, fsz)]) (l2 := [(11, 32, 64)])
      (List.append_assoc si.dirty [(0, 0, fsz)] [(11, 32, 64)]).symm (by decide +kernel)
      (by decide +kernel) hs (o := 32 * (h - 2)) (n := 96) (by omega) (by decide)
      (by show some (_, 96) = _; rw [g103]) ?_ ?_⟩)
    · intro q hq
      rw [show si2.aliases = [(.bin .add .W64 (.var 73) (.var 95), 11, 64)] from rfl,
        List.mem_singleton] at hq
      subst hq
      refine alias_add (bg := 103) rfl ?_
      rw [gn (j := 73) rfl, gn (j := 95) rfl, g103]
      show g 73 + g 95 = _
      rw [h95, show BitVec.ofInt 64 64 = BitVec.ofNat 64 64 from rfl, Repr.addr_add]
      congr 2
      omega
    · refine ⟨es, _, s, sortG_ghosts (fun j hj => gn (by revert j; decide))
        (hmem hm (by decide +kernel) (by decide +kernel)), hpm,
        sok_congr hsok fun j hj => gn (by revert j; decide),
        loopG_congr hlg fun j hj => gn (by revert j; decide), by omega, hhi,
        by rw [gn (j := 95) rfl]; exact h95, by rw [g103, gn (j := 73) rfl]; rfl,
        by rw [gn (j := 97) rfl, gn (j := 73) rfl]; exact h97⟩

/-- **From `si2`**: entry `h - 2` above the entry taken out, the hole moves down (`si` at
`h - 1`); else the hole at `h - 1` (`sw`). -/
theorem si2_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj i h : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S si2 (PSi2 rt r cj i h) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ r.In S si (PSi rt r cj i (h - 1)) st' ∨
      r.In S sw (PSw rt r cj i (h - 1)) st') st := by
  obtain ⟨es, ys, s, hs, hp, hsok, hlg, h2h, hhi, h95, h103, h97⟩ := hA.p
  have hlg0 := hlg
  obtain ⟨h2, h20, hi, h92, h93⟩ := hlg0
  have hs0 := hs
  obtain ⟨-, he, hl, h77, hL, hmap, hnw⟩ := hs0
  have hst := fun {Sl : SState} {d' : MachineData} (hm : Match (si2.envAt r.k g st.data) Sl d')
      (hw : writesWithin Sl [(0, 0, fsz)] = true) =>
    sortG_stack hr hs (hm.sameOutside_within hA.wf hw)
      (hm.kept_ro hA.wf) hm.df fun a ha => lim0_scratch hr.2 hS hA rfl ha
  have h95' : BinOp.apply .add .W64 (g 95) (BitVec.ofNat 64 18446744073709551584) =
      BitVec.ofNat 64 (32 * (h - 1)) := by
    rw [add64, h95, sub32_lit (by omega)]
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wSi2 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the hole moves down
    let σ : List (Nat × Sym) :=
      [(94, .var 103), (95, .bin .add .W64 (.var 95) (.lit 18446744073709551584))]
    have g94 : gOf σ (si2.envAt r.k g st.data) 94 = g 73 + BitVec.ofNat 64 (32 * (h - 2)) := by
      rw [gOf_some (j := 94) rfl]; exact h103
    have g95 : gOf σ (si2.envAt r.k g st.data) 95 = BitVec.ofNat 64 (32 * (h - 1)) := by
      rw [gOf_some (j := 95) rfl]; exact h95'
    refine .done _ (.inl ⟨_, next_buf (B := si) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc (σ := σ) (lim := [(0, 0, fsz)]) (by decide +kernel)
      (by decide) rfl (by decide) rfl (l1 := si2.dirty ++ [(0, 0, fsz)]) (l2 := [])
      (List.append_nil _).symm (by decide +kernel) rfl hs (o := 32 * (h - 2)) (n := 64)
      (by omega) (by decide) (by show some (_, 64) = _; rw [g94]) ?_ ?_⟩)
    · intro q hq
      rw [show si.aliases = [(.bin .add .W64 (.var 73) (.var 95), 11, 32)] from rfl,
        List.mem_singleton] at hq
      subst hq
      refine alias_add (bg := 94) rfl ?_
      rw [gn (j := 73) rfl, g95, g94]
      show g 73 + _ = _
      rw [show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, Repr.addr_add]
      congr 2
      omega
    · refine ⟨es, ys, s, sortG_ghosts (fun j hj => gn (by revert j; decide))
        (hst hm (by decide +kernel)), hp,
        sok_congr hsok fun j hj => gn (by revert j; decide),
        loopG_congr hlg fun j hj => gn (by revert j; decide), by omega, by omega, g95,
        by rw [g94, gn (j := 73) rfl, show h - 1 - 1 = h - 2 by omega]; rfl,
        by rw [gn (j := 97) rfl, gn (j := 73) rfl]; exact h97⟩
  · -- the hole stays at `h - 1`
    let σ : List (Nat × Sym) :=
      [(101, .bin .add .W64 (.var 73) (.bin .add .W64 (.var 95) (.lit 18446744073709551584))),
        (102, .bin .add .W64 (.var 73) (.var 95))]
    have g101 : gOf σ (si2.envAt r.k g st.data) 101 = g 73 + BitVec.ofNat 64 (32 * (h - 1)) := by
      rw [gOf_some (j := 101) rfl]
      show BinOp.apply .add .W64 (g 73)
        (BinOp.apply .add .W64 (g 95) (BitVec.ofNat 64 18446744073709551584)) = _
      rw [h95', add64]
    have g102 : gOf σ (si2.envAt r.k g st.data) 102 = g 73 + BitVec.ofNat 64 (32 * h) := by
      rw [gOf_some (j := 102) rfl]
      show BinOp.apply .add .W64 (g 73) (g 95) = _
      rw [add64, h95]
    refine .done _ (.inr ⟨_, next_buf (B := sw) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc (σ := σ) (lim := [(0, 0, fsz)]) (by decide +kernel)
      (by decide) rfl (by decide) rfl (l1 := si2.dirty ++ [(0, 0, fsz)]) (l2 := [])
      (List.append_nil _).symm (by decide +kernel) rfl hs (o := 32 * (h - 1)) (n := 32)
      (by omega) (by decide) (by show some (_, 32) = _; rw [g101]) ?_ ?_⟩)
    · intro q hq
      rw [show sw.aliases = [(.var 102, 11, 32)] from rfl, List.mem_singleton] at hq
      subst hq
      refine alias_var (bg := 101) rfl ?_
      rw [g102, g101, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, Repr.addr_add]
      congr 2
      omega
    · refine ⟨es, ys, s, sortG_ghosts (fun j hj => gn (by revert j; decide))
        (hst hm (by decide +kernel)), hp,
        sok_congr hsok fun j hj => gn (by revert j; decide),
        loopG_congr hlg fun j hj => gn (by revert j; decide), by omega,
        by rw [g101, gn (j := 73) rfl]; rfl, by rw [g102, g101, Repr.addr_add]; congr 2; omega,
        by rw [gn (j := 97) rfl, gn (j := 73) rfl]; exact h97⟩

/-- **From `sw`**: the entry taken out put back at the hole; to the next entry (`ss`) or the end
(`psh`). -/
theorem sw_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj i j : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S sw (PSw rt r cj i j) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ r.In S psh (PPsh rt r cj) st' ∨
      r.In S ss (PSs rt r cj (i + 1)) st') st := by
  obtain ⟨es, ys, s, hs, hp, hsok, hlg, hj, h101, h102, h97⟩ := hA.p
  have hlg0 := hlg
  obtain ⟨h2, h20, hi, h92, h93⟩ := hlg0
  have hs0 := hs
  obtain ⟨-, he, hl, h77, hL, hmap, hnw⟩ := hs0
  have h11 : (sw.regions g)[11]? = some (g 73 + BitVec.ofNat 64 (32 * j), 32) := by
    rw [Cut.regions_get, show sw.rs[11]? = some (101, 32) from rfl, Option.map_some, h101]
  have hb11 : (sw.envAt r.k g st.data).regions[11]? = some (g 73 + BitVec.ofNat 64 (32 * j), 32) :=
    h11
  have hmem : ∀ {Sl : SState} {d' : MachineData}, Match (sw.envAt r.k g st.data) Sl d' →
      writesWithin Sl [(0, 0, fsz), (11, 0, 32)] = true →
      (∀ t < 8, findWrite 11 (0 + t) Sl.mem = some (.var 98, t)) →
      (∀ t < 8, findWrite 11 (8 + t) Sl.mem = some (.var 99, t)) →
      (∀ t < 8, findWrite 11 (16 + t) Sl.mem = some (.var 100, t)) →
      (∀ t < 8, findWrite 11 (24 + t) Sl.mem = some (.var 96, t)) →
      SortG rt r cj es (ys.set j s) g d' := by
    intro Sl d' hm hw w0 w8 w16 w24
    have hsame := hm.sameOutside_within hA.wf hw
    refine sortG_buf hr hs (by omega) hsame (hm.kept_ro hA.wf) hm.df
      (lim_sort hr hS hA rfl hnw h11 (by omega) (by decide) fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact .inl rfl
        · exact .inr ⟨rfl, by decide⟩)
      (elems_set he (fun i' hi' hne => sort_keep hr hS hA rfl hs hsame h11 (by omega) (by decide)
        (by omega) fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact .inl rfl
          · exact .inr ⟨rfl, by simp only; omega⟩) ?_) (by rw [List.length_set, hl])
    rw [elemAddr_eq]
    exact elem_written hm hb11 (by decide) hsok w0 w8 w16 w24
  have hend : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 97) (.lit 32)) (.var 92)).eval
      (sw.envAt r.k g st.data) = decide (i + 1 + 1 = es.length) :=
    end_cond (v := g 73) (sz := 32) (i := i + 1) h97 h92 (by omega) hi (by decide)
  have hpm : (ys.set j s).Perm es := hp
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wSw ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · simp only [CondsOk, AllOf] at hc
    refine .done _ (.inl ⟨_, next_nob (B := psh) hr hS hA (by decide +kernel) hm hpc (σ := [])
      (lim := [(0, 0, fsz), (11, 0, 32)]) (by decide +kernel) rfl (by decide) rfl rfl
      (l1 := sw.dirty ++ [(0, 0, fsz)]) (l2 := [(11, 0, 32)])
      (List.append_assoc sw.dirty [(0, 0, fsz)] [(11, 0, 32)]).symm
      (by decide +kernel) (by decide +kernel)
      ⟨_, vecG_of_sortG (sortG_ghosts (fun j hj => gn (by revert j; decide))
        (hmem hm (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))) hpm⟩⟩)
  · simp only [CondsOk, AllOf] at hc
    have hiL : i + 1 + 1 ≠ es.length := by
      have := hc.1; rw [hend] at this; exact of_decide_eq_false this
    let σ : List (Nat × Sym) := [(91, .var 97), (93, .bin .add .W64 (.lit 32) (.var 93))]
    have g91 : gOf σ (sw.envAt r.k g st.data) 91 = g 73 + BitVec.ofNat 64 (32 * (i + 1)) := by
      rw [gOf_some (j := 91) rfl]; exact h97
    refine .done _ (.inr ⟨_, next_buf (B := ss) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc (σ := σ) (lim := [(0, 0, fsz), (11, 0, 32)]) (by decide +kernel)
      (by decide) rfl (by decide) rfl (l1 := sw.dirty ++ [(0, 0, fsz)]) (l2 := [(11, 0, 32)])
      (List.append_assoc sw.dirty [(0, 0, fsz)] [(11, 0, 32)]).symm (by decide +kernel)
      (by decide +kernel) hs (o := 32 * (i + 1)) (n := 64) (by omega) (by decide)
      (by show some (_, 64) = _; rw [g91]) (fun q hq => by cases hq) ?_⟩)
    refine ⟨es, _, sortG_ghosts (fun j hj => gn (by revert j; decide))
      (hmem hm (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)), hpm,
      ⟨h2, h20, by omega, by rw [gn (j := 92) rfl, gn (j := 73) rfl]; exact h92, ?_⟩,
      by rw [g91, gn (j := 73) rfl]; rfl⟩
    rw [gOf_some (j := 93) rfl]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 93) = _
    rw [add64, h93, ← BitVec.ofNat_add]
    congr 1
    omega

/-- **The insertion of entry `i + 1`**, from the hole at `h`: to the next entry or the end. -/
theorem si_run (hr : r.Ok rt S) (hS : fsz ≤ S) {cj i : Nat} :
    ∀ h (g : Nat → BitVec 64) (st : MachineState), r.At S si (PSi rt r cj i h) g st →
      Eventually (step1 Host.exe) (fun st' ↦ r.In S psh (PPsh rt r cj) st' ∨
        r.In S ss (PSs rt r cj (i + 1)) st') st := by
  intro h
  induction h with
  | zero =>
    intro g st hA
    obtain ⟨_, _, _, _, _, _, _, h1, _⟩ := hA.p
    omega
  | succ h ih =>
    intro g st hA
    refine Eventually.bind (si_step hr hS hA) fun st1 h1 => ?_
    rcases h1 with ⟨g1, hB⟩ | ⟨g1, hB⟩
    · exact sw_step hr hS hB
    · refine Eventually.bind (si2_step hr hS hB) fun st2 h2 => ?_
      rcases h2 with ⟨g2, hC⟩ | ⟨g2, hC⟩
      · exact ih g2 st2 hC
      · exact sw_step hr hS hC

/-- **The insertion sort's outer loop**, from entry `i`, to the end. -/
theorem ss_run (hr : r.Ok rt S) (hS : fsz ≤ S) {cj : Nat} :
    ∀ b i (g : Nat → BitVec 64) (st : MachineState), 20 - i ≤ b →
      r.At S ss (PSs rt r cj i) g st →
      Eventually (step1 Host.exe) (fun st' ↦ r.In S psh (PPsh rt r cj) st') st := by
  intro b
  induction b with
  | zero =>
    intro i g st hb hA
    obtain ⟨_, _, _, _, ⟨_, h20, hi, _⟩, _⟩ := hA.p
    omega
  | succ b ih =>
    intro i g st hb hA
    obtain ⟨_, _, _, _, ⟨_, h20, hi, _⟩, _⟩ := hA.p
    refine Eventually.bind (ss_step hr hS hA) fun st1 h1 => ?_
    rcases h1 with h | ⟨g1, hB⟩ | ⟨g1, hB⟩
    · exact .done _ h
    · exact ih (i + 1) g1 st1 (by omega) hB
    · refine Eventually.bind (si_run hr hS _ g1 st1 hB) fun st2 h2 => ?_
      rcases h2 with h | ⟨g2, hC⟩
      · exact .done _ h
      · exact ih (i + 1) g2 st2 (by omega) hC

/-! ## `driftsort_main` -/

/-- **After `driftsort_main`**: the buffer a permutation of the entries. -/
def PDa (rt : Runtime) (r : Run) (cj : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ es ys, SortG rt r cj es ys g d ∧ ys.Perm es

/-- A callee's scratch stack, its RSP `fsz` below the entry's, is the function's outer memory. -/
theorem scratch_out (hr : r.Ok rt S) {Sd : Nat} (hSd : Sd + fsz ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf r.m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (h : scratch d Sd a) :
    Out r.σ0 S r.m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hr.2
  have h1 : (rspOf d).toNat = (rspOf r.m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  refine .inr ?_
  unfold scratch at h
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at h
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- **From `da`** to `psh`. -/
theorem da_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S da (PDa rt r cj) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ r.In S psh (PPsh rt r cj) st') st := by
  obtain ⟨es, ys, hs, hp⟩ := hA.p
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wDa ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  refine .done _ ⟨_, next_nob (B := psh) hr hS hA (by decide +kernel) hm hpc (σ := [])
    (lim := [(0, 0, fsz)]) (by decide +kernel) rfl (by decide) rfl rfl
    (l1 := da.dirty ++ [(0, 0, fsz)]) (l2 := []) (List.append_nil _).symm (by decide +kernel)
    rfl ⟨ys, vecG_of_sortG (sortG_ghosts (fun j hj => gn (by revert j; decide))
      (sortG_stack hr hs (hm.sameOutside_within hA.wf (by decide +kernel)) (hm.kept_ro hA.wf) hm.df
        fun a ha => lim0_scratch hr.2 hS hA rfl ha)) hp⟩⟩

/-- An allocation failure's entry is a stop entry. -/
private theorem atStop_of_alloc {st : MachineState} (h : ProverAsm.Statement.AtAllocFailure st) :
    AtStop st := by
  obtain ⟨l, hl, hpc⟩ := h
  have hsub : ∀ l ∈ ProverAsm.Statement.allocFailureEntries, l ∈ stopEntries := by decide +kernel
  exact ⟨l, hsub l hl, hpc⟩

/-- **From `srt`**: `psh` below two entries; the insertion sort from 2 to 20; `driftsort_main`
from 21, which may stop on an allocation failure. -/
theorem srt_step {Sd : Nat} (hdrift : DriftsortBcSpec rt Sd) (hSd : Sd + fsz ≤ S) (hr : r.Ok rt S)
    {cj : Nat} {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S srt (PSrt rt r cj) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ r.In S psh (PPsh rt r cj) st' ∨
      r.In S ss (PSs rt r cj 0) st' ∨ r.In S da (PDa rt r cj) st' ∨ AtStop st') st := by
  have hS : fsz ≤ S := by omega
  obtain ⟨es, hv⟩ := hA.p
  have hv0 := hv
  obtain ⟨-, he, h77, hL, hmap, hnw⟩ := hv0
  have hs := sortG_of_vecG hv
  have hlt : (Sym.var 77).eval (srt.envAt r.k g st.data) = BitVec.ofNat 64 es.length := h77
  have hcmp : ∀ c : Nat, c < 2 ^ 14 →
      (SBool.cmp .ult .W64 (.var 77) (.lit c)).eval (srt.envAt r.k g st.data) =
        decide (es.length < c) := fun c hc => by
    rw [ev_ult, hlt, ev_lit, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hst := fun {Sl : SState} {d' : MachineData} (hm : Match (srt.envAt r.k g st.data) Sl d')
      (hw : writesWithin Sl [(0, 0, fsz)] = true) =>
    sortG_stack hr hs (hm.sameOutside_within hA.wf hw)
      (hm.kept_ro hA.wf) hm.df fun a ha => lim0_scratch hr.2 hS hA rfl ha
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wSrt ⟨rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `driftsort_main`
    simp only [CondsOk, AllOf, ev_not, hcmp 21 (by decide), hcmp 2 (by decide)] at hc
    have h21 : 21 ≤ es.length := by simp at hc; omega
    have hs1 := hst hm (by decide +kernel)
    have hs10 := hs1
    obtain ⟨⟨hb1, -⟩, he1, -, -, -, hmap1, -⟩ := hs10
    obtain ⟨σ1, hrt1⟩ := rtIn_iff.mp hb1.2.2.2.2.2.2.2.2.2.2.2
    have hrt10 := hrt1
    obtain ⟨hdf1, hrtA, -, -, -, ⟨-, how⟩, hnf, -, -⟩ := hrt10
    have hk0 : Kept r.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hb0 : (srt.envAt r.k g st.data).regions[0]? = some (g 17, fsz + 8) := rfl
    have hrsp : rspOf st1.data = rspOf r.m0 - BitVec.ofNat 64 fsz := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (srt.envAt r.k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0, base17 hA]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = g 73 := hm.regs .rdi (.var 73) rfl
    have hrsi : reg st1.data .rsi = BitVec.ofNat 64 es.length := (hm.regs .rsi (.var 77) rfl).trans h77
    have hxv : (g 73, 32 * es.length) ∈ vecBlock 32 es.length (g 73).toNat := by
      have := mem_vecBlock (size := 32) (ptr := (g 73).toNat) (cap := es.length) (by omega)
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    have hx := mem_nb_vec (r := r) (g := g) (d := st1.data) (cj := cj)
      (List.mem_append_right (es.flatMap valBlock) hxv)
    have hxl := (how _ hx).2.1
    have hsc : ∀ a, scratch st1.data Sd a → scratchRet r.m0 S a := fun a h =>
      scratch_call hr.2 hSd hrsp (scratch_sub h)
    have hbytes : BytesAt st1.data.dmem (g 73) (es.map entBytes).flatten := by
      have := elems_bytes es (g 73).toNat he1
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    have hlen : ((es.map entBytes).flatten).length = 32 * es.length := by
      have : List.length ∘ entBytes = fun _ ↦ 32 := funext entBytes_length
      simp [List.length_flatten, this, Nat.mul_comm]
    have hPc : DriftsortBcPre rt Sd σ1 (es.map entBytes) st1.data := by
      refine ⟨rtPre_call hr.2 hSd hrtA hk0 hrsp, hdf1, ?_, by rw [List.length_map]; omega,
        by rw [List.length_map]; exact hL, fun e he' => ?_, by rw [hrdi]; exact hbytes,
        fun q hq => ?_, by rw [hrdi, List.length_map]; exact hrtA.2.1.2.2.1 _ hxl⟩
      · rw [hrsi, List.length_map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · obtain ⟨v, -, rfl⟩ := List.mem_map.mp he'; exact entBytes_length v
      · rw [List.mem_singleton] at hq
        subst hq
        simp only [List.length_map, hrdi]
        refine ⟨hmap1, hnw, fun i hi => ⟨hrtA.2.1.1.1 _ hxl i hi, fun h => ?_⟩⟩
        refine live_off_stack hr.2 hnf hxl hi (scratch_call hr.2 hSd hrsp h)
    refine Eventually.mono (At2.callS (Stp := ProverAsm.Statement.AtAllocFailure) (B := da)
      (P' := PDa rt r cj)
      (H' := Hp r.σ0 r.m0) hA hm hpc (hdrift σ1 (es.map entBytes)) hPc rfl (σ := []) (res := [])
      (resM := []) (p := 11) (lim := [(0, 0, fsz)]) (clim := []) (cp := [])
      (Rc := fun a => σ1.own a ∨ scratch st1.data Sd a ∨ InRange (g 73) (32 * es.length) a ∨
        (st1.data.dmem.get? a).isNone) (by decide +kernel) ?_)
      fun st2 h => h.elim (fun h => .inr (.inr (.inl ⟨_, h⟩))) fun h => .inr (.inr (.inr
        (atStop_of_alloc h)))
    intro st2 ⟨σ2, es', hdf2, ⟨hpost, hng⟩, hkl, hlv, hperm, hbytes2⟩
    rw [hrdi, List.length_map] at hpost
    rw [hrdi] at hbytes2
    have hgv : ∀ j, gC [] [] [] (srt.envAt r.k g st.data) st2.data j = g j := fun j => rfl
    obtain ⟨ys, hyp, hym⟩ := perm_map_ex entBytes hperm es rfl
    have hys : ElemsAt st2.data.dmem (g 73).toNat ys := by
      refine bytes_elems ys _ (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hym]; exact hbytes2)
        fun v hv => elems_ok he1 v (hyp.mem_iff.mp hv)
    refine ⟨CallEff.of_rtpost hpost hk0 (fun a h => (hrtA.2.2 a h).imp .inl id)
      (fun a h => .inl (scratch_out hr hSd hrsp h))
      (fun a h => by
        obtain ⟨i, hi, rfl⟩ := off_of_inRange hnw h
        exact ((how _ hx).2.2 i hi).imp .inl id)
      (fun r' b n hr' i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r' b n hr' i hi)) ?_,
      fun c hc => absurd hc List.not_mem_nil, fresh2_none (B := da) (by decide),
      fun q hq => absurd hq (by rw [show da.aliases = [] from rfl]; exact List.not_mem_nil), ?_, ?_, ?_⟩
    · intro r' b n hr' i hi h
      have hr11 : r' < 11 := regions_lt (B := srt.toCut) hr'
      rcases base_cases hr.2 hS hA rfl hr11 hr' with hf | hmn
      · obtain ⟨rfl, rfl, rfl, hf⟩ := hf
        have hsr := hf i hi
        obtain ⟨hm0, ho0⟩ := stack_ok hr.2 hsr
        rcases h with h | h | h
        · rcases hrtA.2.2 _ h with h | h
          · exact ho0 h
          · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm0; cases hm0
        · -- the frame is above the callee's stack
          obtain ⟨hS0, hS1⟩ := stack_facts hr.2
          have h1 : (rspOf st1.data).toNat = (rspOf r.m0).toNat - fsz := by
            rw [hrsp, toNat_sub_ofNat (by omega)]
          have h2 : (g 17 + BitVec.ofNat 64 i).toNat = (rspOf r.m0).toNat - fsz + i := by
            rw [base17 hA, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega),
              toNat_sub_ofNat (by omega)]
          unfold scratch at h
          rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega),
            h2] at h
          omega
        · obtain ⟨j, hj, he'⟩ := off_of_inRange hnw h
          rw [he'] at hsr
          exact live_off_stack hr.2 hnf hxl hj hsr
      · have hmi := hmn i hi
        rcases h with h | h | h
        · rcases hrtA.2.2 _ h with h | h
          · exact hmi.2.1 h
          · exact hmi.not_unm h
        · exact hmi.2.2 (hsc _ h)
        · obtain ⟨j, hj, he'⟩ := off_of_inRange hnw h
          rw [he'] at hmi
          rcases (how _ hx).2.2 j hj with h | h
          · exact hmi.2.1 h
          · exact hmi.not_unm h
    · rw [show da.bounds = sAl from rfl]
      exact bd_sort hr hS (by
        rw [Env.base_eq (n := fsz + 8) (by show (da.regions _)[0]? = _; rfl)]
        exact base17 hA)
    · exact fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h => .inr (.inl h))
    · refine ⟨es, ys, sortG_ghosts (fun j _ => hgv j) (sortG_call hr hSd hs1 (by omega) hrt1 hk0
        hrsp hpost hdf2 hkl hlv hys hyp.length_eq), hyp⟩
  · -- the insertion sort
    simp only [CondsOk, AllOf, ev_not, hcmp 21 (by decide), hcmp 2 (by decide)] at hc
    have h21 : es.length < 21 := by simp at hc; omega
    have h2 : 2 ≤ es.length := by simp at hc; omega
    let σ : List (Nat × Sym) := [(91, .var 73),
      (92, .bin .add .W64 (.var 73) (.bin .shl .W64 (.var 77) (.lit 5))), (93, .lit 32)]
    refine .done _ (.inr (.inl ⟨_, next_buf (B := ss) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc (σ := σ) (lim := [(0, 0, fsz)]) (by decide +kernel)
      (by decide) rfl (by decide) rfl (l1 := srt.dirty ++ [(0, 0, fsz)]) (l2 := [])
      (List.append_nil _).symm (by decide +kernel) rfl hs (o := 0) (n := 64) (by omega) (by decide)
      (by show some (gOf σ _ 91, 64) = _; rw [gOf_some (j := 91) rfl]; simp)
      (fun q hq => by cases hq) ?_⟩))
    refine ⟨es, es, sortG_ghosts (fun j hj => gn (by revert j; decide)) (hst hm (by decide +kernel)),
      List.Perm.refl _, ⟨h2, by omega, by omega, ?_, by rw [gOf_some (j := 93) rfl]; rfl⟩,
      by rw [gOf_some (j := 91) rfl, gn (j := 73) rfl]; simp⟩
    rw [gOf_some (j := 92) rfl, gn (j := 73) rfl]
    show BinOp.apply .add .W64 (g 73) (BinOp.apply .shl .W64 (g 77) (BitVec.ofNat 64 5)) = _
    rw [h77, shl5 hL, add64]
    rfl
  · -- below two entries
    refine .done _ (.inl ⟨_, next_nob (B := psh) hr hS hA (by decide +kernel) hm hpc (σ := [])
      (lim := [(0, 0, fsz)]) (by decide +kernel) rfl (by decide) rfl rfl
      (l1 := srt.dirty ++ [(0, 0, fsz)]) (l2 := []) (List.append_nil _).symm (by decide +kernel)
      rfl ⟨es, vecG_of_sortG (sortG_ghosts (fun j hj => gn (by revert j; decide))
        (hst hm (by decide +kernel))) (List.Perm.refl _)⟩⟩)

/-- **The sort** (`SortStep`), `driftsort_main` by its contract. -/
theorem sort_step {Sd : Nat} (hdrift : DriftsortBcSpec rt Sd) (hSd : Sd + fsz ≤ S) :
    SortStep rt S := by
  intro r hr cj g st hA
  have hS : fsz ≤ S := by omega
  refine Eventually.bind (srt_step hdrift hSd hr hA) fun st1 h1 => ?_
  rcases h1 with h | ⟨g1, hB⟩ | ⟨g1, hB⟩ | h
  · exact .done _ (.inr h)
  · exact Eventually.mono (ss_run hr hS 20 0 g1 st1 (by omega) hB) fun _ h => .inr h
  · exact Eventually.mono (da_step hr hS hB) fun _ h => .inr h
  · exact .done _ (.inl h)

end

end

#guard_axioms sort_step

end ProverX64V3Clmul.Shim.ProgramNew.Coll
