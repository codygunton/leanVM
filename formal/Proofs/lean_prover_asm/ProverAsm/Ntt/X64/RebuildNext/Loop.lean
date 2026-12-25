module

public import ProverAsm.Ntt.X64.RebuildNext.Malloc
public import ProverAsm.Heavy
public meta import ProverAsm.Ntt.X64.RebuildNext.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.OpeningsRebuildNext

/-!
# `next`, x86v3clmul: the scan, and the contract

- `wScan0`, `wScan`: the scan's walks, their leaves checked by the kernel (in the module that
  uses them: a walk's states are not exported);
- `scan0_step`: one element left calls `malloc(8)`; else the scan's head with `i = 1`;
- `scan_step`: element `i` with another key, or the slice's end, calls `malloc(8 L)`; else the head
  with `i + 1`. The leaves at directive 109 (`panic_fmt`) are ruled out by their conditions;
- `scan_spec`: the scan by the measure `len - i` (`Cfg.spec2`);
- `entry_spec`, **`next_spec`**: from the entry, the return as `NextPost` says, or a stop.
-/

namespace ProverAsm.Ntt.X64.RebuildNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Contract.Commit.RebuildNext ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.OpeningsRebuildNext (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

sym_walk wScan0 := run code (jumpTable code) cuts scan0.i scan0.S
sym_walk wScan := run code (jumpTable code) cuts scan.i scan.S

/-! ## Keys and roles -/

/-- `g & 63` in 32 bits is `g`. -/
theorem and63 {g : Nat} (hg : g < 64) :
    BinOp.apply .and .W32 (BitVec.ofNat 64 g) (BitVec.ofNat 64 63) = BitVec.ofNat 64 g := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, toNat_ext, low, Width.bits, BitVec.toNat_and, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : g < 2 ^ 64), Nat.mod_eq_of_lt (by omega : g < 2 ^ 32),
    show 63 % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by omega)]

/-- **A key**: `v >> g`, the shift count `g < 64`. -/
theorem shr_key {v g : Nat} (hv : v < 2 ^ 64) (hg : g < 64) :
    (BinOp.apply .shr .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 g)).toNat = v / 2 ^ g := by
  have hs : g % 2 ^ 64 % 2 ^ 8 &&& 63 = g := by
    rw [Nat.mod_eq_of_lt (by omega : g < 2 ^ 64), Nat.mod_eq_of_lt (by omega : g < 2 ^ 8),
      show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega)]
  simp only [BinOp.apply, ext_W64, shiftCount, shiftMask, low, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.setWidth_eq]
  rw [hs]
  show ((BitVec.ofNat 64 v) >>> g).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.shiftRight_eq_div_pow]

/-- Two keys are equal as words iff they are as numbers. -/
theorem shr_eq_iff {v w g : Nat} (hv : v < 2 ^ 64) (hw : w < 2 ^ 64) (hg : g < 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 g) =
      BinOp.apply .shr .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 g) ↔ v / 2 ^ g = w / 2 ^ g := by
  rw [← shr_key hv hg, ← shr_key hw hg]
  exact ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩

/-- The scan's roles: `preRoles`, then element `i` at offset `o`. -/
abbrev scanRoles (o : Nat) : List Rg := preRoles ++ [.slice o 8]

theorem scan_ro (o : Nat) : ∀ r (h : r < (scanRoles o).length),
    r ∈ scan.ro ↔ (scanRoles o)[r].rw = false := by
  intro r h
  simp only [scanRoles, preRoles, List.length_append, List.length_cons, List.length_nil] at h
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r
  all_goals first | omega | simp [scanRoles, scan, scan0, preRoles, Rg.rw]

theorem scan_nodup {o : Nat} (ho : o ≠ 0) : (scanRoles o).Nodup := by
  simp [scanRoles, preRoles, Ne.symm ho]

theorem scan_ok {c : Call} {o : Nat} (ho : o + 8 ≤ 8 * c.len) : ∀ x ∈ scanRoles o, x.Ok c := by
  simp only [scanRoles, preRoles, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp only [Rg.Ok] <;> omega

theorem preRoles_ok {c : Call} (h : 1 ≤ c.len) : ∀ x ∈ preRoles, x.Ok c := by
  simp [preRoles, Rg.Ok]; omega

section
variable [Host] {k : Nat}

/-! ## Words at the scan's cuts -/

/-- Element `j` of the slice, loaded at a cut before the call from its region. -/
theorem elem_load {c : Call} (he : Entry c) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) NoH A P g st)
    (hAd : A.dirty = [(0, 32, 80)])
    (h0 : (A.envAt k g st.data).regions[0]? = some (c.base, 88)) {r j : Nat}
    (hr : (A.envAt k g st.data).regions[r]? = some (off c.x.ptr (8 * j), 8)) (hj : j < c.len) :
    (A.envAt k g st.data).load r 0 8 = BitVec.ofNat 64 (c.x.rest.getD j 0) :=
  load_of hr (keep_pre hA (by rw [hAd]; decide) h0
    (src_clean he (o := 8 * j) (w := 8) (by simp only [Call.len] at hj ⊢; omega) (by decide))
    (Apart.symm' (Rg.apart_rw he (x := .frame) (y := .slice (8 * j) 8) rfl (fun h => by cases h)
      (show (Rg.slice (8 * j) 8).Ok c from ⟨by simp only [Call.len] at hj ⊢; omega, by decide⟩)))
    (by decide) (usize_off0 (rest_word he hj)))

/-- The scan's aliases hold where the ghosts and the iterator's words are as `Ps` says. -/
theorem scan_aliases {c : Call} (he : Entry c) {g' : Nat → BitVec 64} {d : MachineData} {i : Nat}
    (hreg : scan.regions g' = (scanRoles (8 * i)).map (·.addr c)) (h19 : g' 19 = c.x.ptr)
    (h26 : g' 26 = BitVec.ofNat 64 i)
    (hit : ∀ {o v}, o + 8 ≤ 48 → UsizeAt c.m0.dmem (off c.it o) v → UsizeAt d.dmem (off c.it o) v) :
    ∀ q ∈ scan.aliases, q.1.eval (scan.envAt k g' d) =
      (scan.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨-, -, i16, i24, i32, i40, -⟩ := he.iter
  have hb : ∀ r, (scan.envAt k g' d).base r =
      (((scanRoles (8 * i)).map (·.addr c))[r]?.map (·.1)).getD 0 := fun r => by
    show (((scan.regions g')[r]?).map (·.1)).getD 0 = _
    rw [hreg]
  have hB2 : (scan.envAt k g' d).regions[2]? = some (c.it, 48) := by
    show (scan.regions g')[2]? = _
    rw [hreg]; rfl
  have hbl : ∀ {o v}, o + 8 ≤ 48 → UsizeAt c.m0.dmem (off c.it o) v →
      (scan.envAt k g' d).load 2 o 8 = BitVec.ofNat 64 v := fun ho hw => load_of hB2 (hit ho hw)
  intro q hq
  simp only [scan, scan0, itAliases, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hb] <;>
    simp only [scanRoles, preRoles, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, Rg.addr, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some, off]
  · show g' 19 = _; rw [h19]; simp
  · show (scan.envAt k g' d).load 2 16 8 = _; rw [hbl (by decide) i16]; simp
  · show (scan.envAt k g' d).load 2 32 8 = _; rw [hbl (by decide) i32]; simp
  · show (scan.envAt k g' d).load 2 24 8 = _; rw [hbl (by decide) i24]; simp
  · show (scan.envAt k g' d).load 2 40 8 = _; rw [hbl (by decide) i40]; simp
  · simp only [addrI, eval_mkAdd64, eval_mkBin, Sym.eval, BinOp.apply, low_W64, ext_W64]
    show g' 19 + g' 26 * _ = _
    rw [h19, h26]
    exact off_mul

/-- **An edge to the scan's head**: from a cut before the call whose leaf writes nothing, the head
with `i` elements of the first's key, element `i` next. -/
theorem scan_edge {c : Call} (he : Entry c) {A : Cut2} {more : List (Nat × Nat)}
    (hrs : A.rs = baseRs ++ itRs ++ more) (hAd : A.dirty = [(0, 32, 80)])
    (hborn : A.born = []) (hlab : A.labels = [(gotLabel "malloc", 3)])
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) NoH A P g st) (hpre : Pre c g st.data)
    {S : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + scan.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A scan 9 S [] = true)
    (hcovd : (A.dirty ++ []).all (covered σ [] A scan) = true)
    (hσ : ∀ j, j < 25 ∨ 29 < j → gOf σ (A.envAt k g st.data) j = g j)
    {i : Nat} (hi1 : 1 ≤ i) (hilt : i < c.len)
    (h25 : gOf σ (A.envAt k g st.data) 25 = BitVec.ofNat 64 (c.x.rest.getD (i - 1) 0))
    (h26 : gOf σ (A.envAt k g st.data) 26 = BitVec.ofNat 64 i)
    (h27 : gOf σ (A.envAt k g st.data) 27 = BitVec.ofNat 64 c.g)
    (h28 : gOf σ (A.envAt k g st.data) 28 = BitVec.ofNat 64 (c.x.rest.getD 0 0))
    (h29 : gOf σ (A.envAt k g st.data) 29 = off c.x.ptr (8 * i))
    (hsame : ∀ j < i, c.x.rest.getD j 0 / 2 ^ c.g = c.x.rest.getD 0 0 / 2 ^ c.g) :
    At2 k c.m0 frameSize (Out c) NoH scan (Ps c) (gOf σ (A.envAt k g st.data)) st' := by
  have hAd' : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ 88 := by rw [hAd]; decide
  obtain ⟨h17, h5, h4, h18⟩ := base_ghosts hA hlab (by
    show (A.regions g)[3]? = _
    rw [Cut.regions_get, hrs]; rfl)
  have hreg0 := regions_roles hrs h17 h5 h4 h18 hpre.g19 hpre.g20 hpre.g21 hpre.g22 hpre.g23
  have h0 : (A.envAt k g st.data).regions[0]? = some (c.base, 88) := by
    show (A.regions g)[0]? = _
    rw [hreg0]; rfl
  have hlen64 : c.len < 2 ^ 64 := he.iter.2.1.1
  have hlim : writesWithin S [] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2
  have hkd : Kept c.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hit' : ∀ {o v}, o + 8 ≤ 48 → UsizeAt c.m0.dmem (off c.it o) v →
      UsizeAt st'.data.dmem (off c.it o) v := fun ho hw =>
    keep_leaf hA hAd' h0 hm hlim (by intro q hq; cases hq) he.it_clean (it_frame he) ho hw
  have hreg : scan.regions (gOf σ (A.envAt k g st.data)) = (scanRoles (8 * i)).map (·.addr c) := by
    rw [regions_roles (A := scan) (more := [(29, 8)]) rfl ((hσ 17 (by omega)).trans h17)
      ((hσ 5 (by omega)).trans h5) ((hσ 4 (by omega)).trans h4) ((hσ 18 (by omega)).trans h18)
      ((hσ 19 (by omega)).trans hpre.g19) ((hσ 20 (by omega)).trans hpre.g20)
      ((hσ 21 (by omega)).trans hpre.g21) ((hσ 22 (by omega)).trans hpre.g22)
      ((hσ 23 (by omega)).trans hpre.g23)]
    simp only [scanRoles, List.map_append, List.map_cons, List.map_nil, h29]
    rfl
  refine hA.next hm hpc hok
    (fresh_roles he hreg (scan_ro _) (scan_nodup (by omega)) (scan_ok (by omega)) rfl hkd 9)
    (scan_aliases he hreg ((hσ 19 (by omega)).trans hpre.g19) h26 hit') (fun q hq => by cases hq)
    (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcovd (h.elim id False.elim))) ?_
  have hi64 : i < 2 ^ 64 := by omega
  refine ⟨⟨(hσ 19 (by omega)).trans hpre.g19, (hσ 20 (by omega)).trans hpre.g20,
      (hσ 21 (by omega)).trans hpre.g21, (hσ 22 (by omega)).trans hpre.g22,
      (hσ 23 (by omega)).trans hpre.g23, (hσ 24 (by omega)).trans hpre.g24, hpre.len1,
      own_leaf hA hborn hpre.own hm hlim (by intro q hq; cases hq)⟩, ?_, ?_, ?_, h27, h28, ?_, ?_⟩ <;>
    rw [h26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
  · exact hi1
  · exact hilt
  · exact h25
  · exact h29
  · exact hsame

/-! ## The scan -/

/-- **`scan0`**: one element calls `malloc(8)`; else the scan's head with `i = 1`. -/
theorem scan0_step (hp : Placed code k) {c : Call} (hmal : MallocSpec c.rt c.S) (he : Entry c)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) NoH scan0 (Pre c) g st) :
    Eventually (step1 Host.exe) (fun st' => (Done c st' ∨ AtStop st') ∨
      ∃ g', At2 k c.m0 frameSize (Out c) NoH scan (Ps c) g' st') st := by
  have hpre := hA.p
  obtain ⟨h17, h5, h4, h18⟩ := base_ghosts hA rfl rfl
  have hreg0 := regions_roles (A := scan0) (more := []) rfl h17 h5 h4 h18 hpre.g19 hpre.g20
    hpre.g21 hpre.g22 hpre.g23
  have hr : ∀ r (h : r < preRoles.length),
      (scan0.envAt k g st.data).regions[r]? = some (preRoles[r].addr c) := fun r h => by
    show (scan0.regions g)[r]? = _
    rw [hreg0, List.map_nil, List.append_nil, List.getElem?_map, List.getElem?_eq_getElem h]
    rfl
  have h0 : (scan0.envAt k g st.data).regions[0]? = some (c.base, 88) := hr 0 (by decide)
  have h4' : (scan0.envAt k g st.data).regions[4]? = some (off c.x.ptr (8 * 0), 8) :=
    hr 4 (by decide)
  have h5' : (scan0.envAt k g st.data).regions[5]? = some (c.x.gp, 8) := hr 5 (by decide)
  have hlen64 : c.len < 2 ^ 64 := he.iter.2.1.1
  have hlen1 := hpre.len1
  have e0 := elem_load he hA rfl h0 h4' (by omega)
  have l5 : (scan0.envAt k g st.data).load 5 0 8 = BitVec.ofNat 64 c.g :=
    load_of h5' (keep_pre hA (by decide) h0 he.gp_clean (Apart.symm' (frame_ro he).1) (by decide)
      (usize_off0 he.gp))
  have hlenEq : ∀ n : Nat, n < 2 ^ 64 → (g 24 = BitVec.ofNat 64 n ↔ c.len = n) := fun n hn => by
    rw [hpre.g24]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64, Nat.mod_eq_of_lt hn] at this
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wScan0 (by walk_ret) ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · -- more than one element: the scan's head, `i = 1`
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, vars_eq] at hc
    have hne : c.len ≠ 1 := fun h => by simp [(hlenEq 1 (by decide)).mpr h] at hc
    refine .done _ (.inr ⟨_, scan_edge he (A := scan0) (more := []) rfl rfl rfl rfl hA hpre hm hpc
      (σ := σScan0) (by decide +kernel) (by decide +kernel) (fun j hj => ?_) (i := 1) le_rfl
      (by omega) e0 rfl ?_ e0 ?_ (fun j hj => by obtain rfl : j = 0 := (by omega); rfl)⟩)
    · simp only [gOf, sv, σScan0, List.lookup_cons]
      rcases hj with hj | hj
      · repeat rw [beq_false_of_ne (by omega)]
        rfl
      · repeat rw [beq_false_of_ne (by omega)]
        rfl
    · show BinOp.apply .and .W32 ((scan0.envAt k g st.data).load 5 0 8) (BitVec.ofNat 64 63) = _
      rw [l5, and63 he.g64]
    · show (mkAdd64 (.var 19) (.lit 8)).eval (scan0.envAt k g st.data) = _
      rw [eval_mkAdd64]
      show g 19 + _ = _
      rw [hpre.g19]
      rfl
  · -- directive 109: the conditions contradict
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, vars_eq] at hc
    have h1 : g 24 = 1#64 := by simpa using hc.2
    simp [h1] at hc
  · -- one element: `malloc(8)`
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, vars_eq] at hc
    have h1 : c.len = 1 := (hlenEq 1 (by decide)).mp (by simpa using hc.2.1)
    have hrun : c.run = c.x.rest.take 1 :=
      firstRun_eq (L := 1) le_rfl (by simp only [Call.len] at h1; omega)
        (fun j hj => by obtain rfl : j = 0 := (by omega); rfl)
        (fun h => absurd h (by simp only [Call.len] at h1; omega))
    refine (malloc_call hmal he (A := scan0) (more := []) rfl rfl rfl rfl hA hpre hm hpc
      (e0 := .load 4 0 8) (len := .lit 1) (len8 := .lit 8) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (L := 1) le_rfl hlen1 hrun rfl rfl e0).bind
      fun st2 ⟨g', h⟩ => (alloc_spec hp he h).mono fun _ h => .inl h

/-- **The scan's head**: element `i` with another key or the slice's end calls `malloc(8 L)`;
else the head with `i + 1`. -/
theorem scan_step (hp : Placed code k) {c : Call} (hmal : MallocSpec c.rt c.S) (he : Entry c)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) NoH scan (Ps c) g st) :
    Eventually (step1 Host.exe) (fun st' => (Done c st' ∨ AtStop st') ∨
      ∃ g', At2 k c.m0 frameSize (Out c) NoH scan (Ps c) g' st' ∧
        c.len - (g' 26).toNat < c.len - (g 26).toNat) st := by
  have hps := hA.p
  have hpre := hps.pre
  obtain ⟨h17, h5, h4, h18⟩ := base_ghosts hA rfl rfl
  have hreg0 := regions_roles (A := scan) (more := [(29, 8)]) rfl h17 h5 h4 h18 hpre.g19
    hpre.g20 hpre.g21 hpre.g22 hpre.g23
  have hr : ∀ r (h : r < preRoles.length),
      (scan.envAt k g st.data).regions[r]? = some (preRoles[r].addr c) := fun r h => by
    show (scan.regions g)[r]? = _
    rw [hreg0, List.getElem?_append_left (by simpa using h), List.getElem?_map,
      List.getElem?_eq_getElem h]
    rfl
  have h0 : (scan.envAt k g st.data).regions[0]? = some (c.base, 88) := hr 0 (by decide)
  have h4' : (scan.envAt k g st.data).regions[4]? = some (off c.x.ptr (8 * 0), 8) :=
    hr 4 (by decide)
  have h9 : (scan.envAt k g st.data).regions[9]? = some (off c.x.ptr (8 * (g 26).toNat), 8) := by
    show (scan.regions g)[9]? = _
    rw [hreg0, ← hps.g29]; rfl
  have hlen64 : c.len < 2 ^ 64 := he.iter.2.1.1
  have h8 := he.slice_lt
  have hi1 := hps.i1
  have hilt := hps.ilt
  have hilt' : (g 26).toNat < c.x.rest.length := hilt
  have hg := he.g64
  have e0 := elem_load he hA rfl h0 h4' (by omega)
  have ei := elem_load he hA rfl h0 h9 hilt
  have hv : ∀ j, c.x.rest.getD j 0 < 2 ^ 64 := fun j => by
    rcases Nat.lt_or_ge j c.len with h | h
    · exact (rest_word he h).1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [Call.len] at h; omega)]
      decide
  have hi26 : g 26 = BitVec.ofNat 64 (g 26).toNat := by simp
  -- the keys the leaves compare: element `i - 1`'s (the first's) and element `i`'s
  have hkey : BinOp.apply .shr .W64 (g 25) (g 27) =
      BinOp.apply .shr .W64 ((scan.envAt k g st.data).load 9 0 8) (g 27) ↔
      c.x.rest.getD 0 0 / 2 ^ c.g = c.x.rest.getD (g 26).toNat 0 / 2 ^ c.g := by
    rw [hps.g25, hps.g27, ei, shr_eq_iff (hv _) (hv _) hg, hps.same _ (by omega)]
  have hult : (g 26).ult (g 24) = true := by
    rw [hpre.g24, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]
    simpa using hilt
  have hlenI : g 24 = g 26 + 1#64 ↔ c.len = (g 26).toNat + 1 := by
    rw [hpre.g24]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64, toNat_add_ofNat _ _ (by omega)] at this
      exact this
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64, toNat_add_ofNat _ _ (by omega)]
      exact h
  have hsameI : ∀ j (h : j < (g 26).toNat), c.x.rest[j]'(by omega) / 2 ^ c.g =
      c.x.rest[0]'(by omega) / 2 ^ c.g := fun j h => by
    have := hps.same j h
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
  have hgetI : c.x.rest.getD (g 26).toNat 0 = c.x.rest[(g 26).toNat]'hilt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some]
  have hget0 : c.x.rest.getD 0 0 = c.x.rest[0]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wScan
    (by simp only [AllOf, Stop.RetOk, and_true, true_and, and_self]; rfl) ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- directive 109: `i` is in the slice
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, vars_eq, hult] at hc
    simp at hc
  · -- element `i` has another key: `malloc(8 i)`
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, vars_eq] at hc
    have hne : c.x.rest.getD 0 0 / 2 ^ c.g ≠ c.x.rest.getD (g 26).toNat 0 / 2 ^ c.g := fun h => by
      simp [hkey.mpr h] at hc
    have hrun : c.run = c.x.rest.take (g 26).toNat :=
      firstRun_eq hi1 (by simp only [Call.len] at hilt; omega) hsameI fun h e => by
        rw [hgetI, hget0] at hne; exact hne e.symm
    refine (malloc_call hmal he (A := scan) (more := [(29, 8)]) rfl rfl rfl rfl hA hpre hm hpc
      (e0 := .load 4 0 8) (len := .var 26) (len8 := .bin .mul .W64 (.var 26) (.lit 8))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hi1 (by omega) hrun hi26 ?_
      e0).bind fun st2 ⟨g', h⟩ => (alloc_spec hp he h).mono fun _ h => .inl h
    show g 26 * BitVec.ofNat 64 8 = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  · -- the same key, more elements: the head with `i + 1`
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, vars_eq] at hc
    have hnl : c.len ≠ (g 26).toNat + 1 := fun h => by simp [hlenI.mpr h, BinOp.apply] at hc
    have heq : c.x.rest.getD 0 0 / 2 ^ c.g = c.x.rest.getD (g 26).toNat 0 / 2 ^ c.g :=
      hkey.mp (by simpa using hc.2)
    have hi1' : (g 26 + 1#64).toNat = (g 26).toNat + 1 := toNat_add_ofNat _ _ (by omega)
    have hB := scan_edge he (A := scan) (more := [(29, 8)]) rfl rfl rfl rfl hA hpre hm hpc
      (σ := σScan) (by decide +kernel) (by decide +kernel) (fun j hj => ?_) (i := (g 26).toNat + 1)
      (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    · refine .done _ (.inr ⟨_, hB, ?_⟩)
      show c.len - (g 26 + 1#64).toNat < _
      rw [hi1']; omega
    · simp only [gOf, sv, σScan, List.lookup_cons]
      rcases hj with hj | hj
      · repeat rw [beq_false_of_ne (by omega)]
        rfl
      · repeat rw [beq_false_of_ne (by omega)]
        rfl
    · show (scan.envAt k g st.data).load 9 0 8 = _
      rw [ei, Nat.add_sub_cancel]
    · show g 26 + 1#64 = _
      apply BitVec.eq_of_toNat_eq
      rw [hi1', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · exact hps.g27
    · exact hps.g28
    · show (mkAdd64 (.var 19) (mkBin .mul .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.lit 8))).eval
        (scan.envAt k g st.data) = _
      rw [eval_mkAdd64, eval_mkBin]
      show g 19 + (g 26 + 1#64) * 8#64 = _
      rw [hpre.g19, show g 26 + 1#64 = BitVec.ofNat 64 ((g 26).toNat + 1) from
        BitVec.eq_of_toNat_eq (by rw [hi1', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
      exact off_mul
    · intro j hj
      rcases Nat.lt_or_ge j (g 26).toNat with h | h
      · exact hps.same j h
      · rw [show j = (g 26).toNat by omega]; exact heq.symm
  · -- the same key, the slice's end: `malloc(8 len)`
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, vars_eq] at hc
    have hl : c.len = (g 26).toNat + 1 := hlenI.mp (by simpa [BinOp.apply] using hc.1)
    have heq : c.x.rest.getD 0 0 / 2 ^ c.g = c.x.rest.getD (g 26).toNat 0 / 2 ^ c.g :=
      hkey.mp (by simpa using hc.2)
    have hrun : c.run = c.x.rest.take c.len :=
      firstRun_eq (by omega) le_rfl (fun j hj => by
        rcases Nat.lt_or_ge j (g 26).toNat with h | h
        · exact hsameI j h
        · have e : c.x.rest[j]'(by omega) = c.x.rest[(g 26).toNat]'hilt := by congr 1; omega
          rw [e, ← hgetI, ← heq, hget0]) (fun h => absurd h (Nat.lt_irrefl _))
    refine (malloc_call hmal he (A := scan) (more := [(29, 8)]) rfl rfl rfl rfl hA hpre hm hpc
      (e0 := .var 28) (len := .var 24) (len8 := .bin .mul .W64 (.var 24) (.lit 8))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) le_rfl hrun hpre.g24
      ?_ hps.g28).bind fun st2 ⟨g', h⟩ => (alloc_spec hp he h).mono fun _ h => .inl h
    show g 24 * BitVec.ofNat 64 8 = _
    rw [hpre.g24]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega

/-- **The scan**: from its head, the return or a stop, by the measure `len - i`. -/
theorem scan_spec (hp : Placed code k) {c : Call} (hmal : MallocSpec c.rt c.S) (he : Entry c)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) NoH scan (Ps c) g st) :
    Eventually (step1 Host.exe) (fun st' => Done c st' ∨ AtStop st') st :=
  Cfg.spec2 (fun _ => scan) (fun _ => NoH) (fun _ => Ps c) (fun _ g _ => c.len - (g 26).toNat)
    (fun _ _ _ h => (scan_step hp hmal he h).mono fun _ h' =>
      h'.imp id fun ⟨g', h2, hlt⟩ => ⟨0, g', h2, hlt⟩) (j := 0) hA

/-- **From the entry**: the return as `NextPost` says, or a stop. -/
theorem entry_spec (hp : Placed code k) {c : Call} (hmal : MallocSpec c.rt c.S) (he : Entry c) :
    Eventually (step1 Host.exe) (fun st => Done c st ∨ AtStop st) ⟨c.m0, Host.addrOf k⟩ :=
  (entry_step hp he (entry_at (k := k) he)).bind fun _ h => h.elim (fun h => .done _ (.inl h))
    fun ⟨_, h⟩ => (scan0_step hp hmal he h).bind fun _ h => h.elim (fun h => .done _ h) fun ⟨_, h⟩ =>
      scan_spec hp hmal he h

end

/-- **`next`'s contract**, given `malloc`'s, for the code placed at `k`. -/
theorem next_spec [Host] {rt : Runtime} {S k : Nat} (hmal : MallocSpec rt S)
    (hp : Placed code k) : NextSpec rt S := by
  intro σ x g next m hpre
  have hlab : Kraken.label! nextLabel = Host.addrOf (k + 0) := hp.label rfl
  rw [hlab, Nat.add_zero]
  exact entry_spec (c := ⟨rt, S, σ, x, g, next, m⟩) hp hmal (Entry.of hpre)

end

#guard_axioms next_spec

end ProverAsm.Ntt.X64.RebuildNext
