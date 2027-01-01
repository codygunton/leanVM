module

public import ProverX64V3Clmul.Execute.PlaceValue.Facts
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `place_value` (x86-64): the entry

- `entry_at`: the entry's cut for the cell (`entryC`) holds at the entry: `entry0`'s
  (`At2.entry2b`, the label regions' words from the GOT slots and the pools' bytes, `TablesAt`)
  with R8 and RDX the cell's literals;
- `entry_step`: from the entry, `malloc(16 n)`'s return at `allocA` with `Pa`.
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.KeccakPlaceValue (code)
open ProverX64V3Clmul.Execute.SegWalk (placedBytes placeValueTables placeValueReads)
open ProverAsm.Statement.Keccak (wordsBytes)
open LeanVM.Protocol.KeccakHash (wordBytes)

public section

/-! ## The pools' bytes -/

/-- **Byte `8 j + i` of words' bytes**: byte `i` of word `j`. -/
theorem wordsBytes_getElem? (ws : List UInt64) {j i : Nat} (hj : j < ws.length) (hi : i < 8) :
    (wordsBytes ws)[8 * j + i]? = some (Sym.byteOf ws[j].toBitVec i) := by
  induction ws generalizing j with
  | nil => cases hj
  | cons w ws ih =>
    show (wordBytes w ++ ws.flatMap wordBytes)[8 * j + i]? = _
    cases j with
    | zero =>
      rw [List.getElem?_append_left (by rw [wordBytes_length]; omega)]
      simpa using wordBytes_getElem? w hi
    | succ j =>
      rw [List.getElem?_append_right (by rw [wordBytes_length]; omega), wordBytes_length,
        show 8 * (j + 1) + i - 8 = 8 * j + i by omega]
      exact ih (by simpa using hj)

theorem ofNat_toNat_u64 (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The entry's cut -/

section
variable [Host] {c : Call}

theorem entry_regions (c : Call) :
    entry0.regions (entryG c.m0 fsz labs) =
      [(c.base, fsz + 8), (c.out, 56), (c.lp, 24), (gotAddr "malloc", 8), (gotAddr "memcpy", 8),
        (gotAddr "free", 8), (addrOf ".LCPI195_0", 32), (addrOf ".LCPI195_1", 8),
        (addrOf ".LCPI195_2", 8), (addrOf ".LCPI195_3", 8), (addrOf ".LCPI195_4", 8),
        (addrOf ".LCPI195_5", 8)] := rfl

/-- The regions the entry's cut reads besides the frame and the result: the lanes' first 24
bytes, the GOT slots and the pools, each apart from the frame and from the result. -/
theorem Entry.reads_apart (he : Entry c) {r : Nat} (hr : 2 ≤ r) {b : BitVec 64} {n : Nat}
    (h : (entry0.regions (entryG c.m0 fsz labs))[r]? = some (b, n)) :
    Apart c.base (fsz + 8) b n ∧ Apart c.out placedBytes b n := by
  have hpool : ∀ l n, (l, n) ∈ placeValueTables.map (fun t ↦ (t.1, t.2.length)) →
      Apart c.base (fsz + 8) (addrOf l) n ∧ Apart c.out placedBytes (addrOf l) n := fun l n h => by
    obtain ⟨t, ht, he'⟩ := List.mem_map.mp h
    cases he'
    have hr := he.reads _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht))
    exact ⟨he.read_frame hr.1 (by
      simp only [placeValueTables, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)), hr.2⟩
  have hl := he.reads _ List.mem_cons_self
  have hlf := he.read_frame hl.1 (by dsimp only; decide)
  rw [entry_regions] at h
  match r, hr, h with
  | 2, _, h =>
    cases h
    have h2 := hl.2
    dsimp only at hlf h2
    unfold Apart at hlf h2 ⊢
    exact ⟨by omega, by omega⟩
  | 3, _, h => cases h; exact ⟨he.got_frame (by decide), he.got_out (by decide)⟩
  | 4, _, h => cases h; exact ⟨he.got_frame (by decide), he.got_out (by decide)⟩
  | 5, _, h => cases h; exact ⟨he.got_frame (by decide), he.got_out (by decide)⟩
  | 6, _, h => cases h; exact hpool _ _ (by decide)
  | 7, _, h => cases h; exact hpool _ _ (by decide)
  | 8, _, h => cases h; exact hpool _ _ (by decide)
  | 9, _, h => cases h; exact hpool _ _ (by decide)
  | 10, _, h => cases h; exact hpool _ _ (by decide)
  | 11, _, h => cases h; exact hpool _ _ (by decide)
  | _ + 12, _, h => simp at h

end

variable [Host] {k : Nat} {c : Call}

/-- **The entry's cut before the split on the cell holds at the entry.** -/
theorem entry_at0 (he : Entry c) :
    At2 k c.m0 fsz (Out c) noH entry0 (Pe c) (entryG c.m0 fsz labs) ⟨c.m0, Host.addrOf k⟩ (rtRel c.σ.own) := by
  set E := entry0.envAt k (entryG c.m0 fsz labs) c.m0 with hV
  have hreg : E.regions = entry0.regions (entryG c.m0 fsz labs) := rfl
  have hclean : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (entry0.regions (entryG c.m0 fsz labs))[r]? = some (b, n) → Clean c b n := by
    intro r b n hr
    rw [entry_regions] at hr
    have pc := fun l n (h : (l, n) ∈ placeValueTables.map fun t ↦ (t.1, t.2.length)) ↦
      pool_clean he h
    match r, hr with
    | 0, hr => cases hr; exact he.frame_clean
    | 1, hr => cases hr; exact he.out_clean
    | 2, hr => cases hr; exact lanes_clean he
    | 3, hr => cases hr; exact he.got_clean (by decide)
    | 4, hr => cases hr; exact he.got_clean (by decide)
    | 5, hr => cases hr; exact he.got_clean (by decide)
    | 6, hr => cases hr; exact pc _ _ (by decide)
    | 7, hr => cases hr; exact pc _ _ (by decide)
    | 8, hr => cases hr; exact pc _ _ (by decide)
    | 9, hr => cases hr; exact pc _ _ (by decide)
    | 10, hr => cases hr; exact pc _ _ (by decide)
    | 11, hr => cases hr; exact pc _ _ (by decide)
    | _ + 12, hr => simp at hr
  have hbase : ∀ r b n, (entry0.regions (entryG c.m0 fsz labs))[r]? = some (b, n) → E.base r = b :=
    fun r b n h => Env.base_eq (n := n) (by rw [hreg]; exact h)
  -- a pool's word `j` holds `ws[j]`
  have pw : ∀ (l : Label) (ws : List UInt64), (l, wordsBytes ws) ∈ placeValueTables →
      ∀ r, E.base r = addrOf l → ∀ j (hj : j < ws.length) (v : Nat), v = ws[j].toNat → ∀ i < 8,
      c.m0.dmem.get? (E.base r + BitVec.ofNat 64 (8 * j + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 v) i) := by
    intro l ws hmem r hr j hj v hv i hi
    have hb := (he.tables _ hmem).1.1
    have hs := wordsBytes_getElem? ws hj hi
    have hlen : 8 * j + i < (wordsBytes ws).length := (List.getElem?_eq_some_iff.mp hs).1
    rw [hr, hv, ofNat_toNat_u64, addrOf, hb _ hlen, ← List.getElem?_eq_getElem hlen, hs]
  have hmal : "malloc" ∈ runtimeSyms := by decide
  have hmcp : "memcpy" ∈ runtimeSyms := by decide
  have hfree : "free" ∈ runtimeSyms := by decide
  refine At2.toRel (At2.entry2b (P := Pe c) (k := k) (m0 := c.m0) (fsz := fsz)
    (rest := [(Reg64.rdi.idx, 56), (Reg64.rcx.idx, 24)]) (labs := labs) (lw := labWords) (ret := 24)
    (ro := baseRo) (bd := bounds0)
    ⟨fun r b n hr => (hclean r b n (by exact hr)).1,
      fun r b n hr => (hclean r b n (by exact hr)).2.1, fun r r' b b' n n' hro hne hr hr' => ?_⟩
    (fun w hw i hi => ?_) (fun r b n hr i hi => (hclean r b n (by exact hr)).2.2 i hi)
    (bounds_ok he (hbase 6 (addrOf ".LCPI195_0") 32 rfl)) rfl)
  · -- the frame and the result are apart from every other region
    change (entry0.regions (entryG c.m0 fsz labs))[r]? = _ at hr
    change (entry0.regions (entryG c.m0 fsz labs))[r']? = _ at hr'
    have hro' : r ∉ baseRo := by exact hro
    have fo := he.out_frame
    have h0 : (entry0.regions (entryG c.m0 fsz labs))[0]? = some (c.base, fsz + 8) := rfl
    have h1 : (entry0.regions (entryG c.m0 fsz labs))[1]? = some (c.out, 56) := rfl
    have h12 : r < 12 := by
      refine Classical.byContradiction fun h => ?_
      rw [entry_regions, List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)] at hr
      cases hr
    rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
      · rw [h0] at hr
        cases hr
        rcases Nat.lt_or_ge r' 2 with hr2' | hr2'
        · obtain rfl : r' = 1 := by omega
          rw [h1] at hr'
          cases hr'
          exact fo
        · exact (he.reads_apart hr2' hr').1
      · rw [h1] at hr
        cases hr
        rcases Nat.lt_or_ge r' 2 with hr2' | hr2'
        · obtain rfl : r' = 0 := by omega
          rw [h0] at hr'
          cases hr'
          exact Apart.symm' fo
        · exact (he.reads_apart hr2' hr').2
    · exact absurd (by simp only [baseRo, List.mem_cons, List.not_mem_nil, or_false]; omega) hro'
  · -- the label regions' words: the GOT slots hold their symbols, the pools their words
    simp only [labWords, poolWords, gotWords, gotSyms, List.mapIdx_cons, List.mapIdx_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    have got : ∀ l ∈ runtimeSyms, ∀ r, E.base r = gotAddr l → i < 8 →
        c.m0.dmem.get? (E.base r + BitVec.ofNat 64 (0 + i)) =
          some (Sym.byteOf (Kraken.label! l).toBitVec i) := fun l hl r hr hi8 => by
      rw [hr, Nat.zero_add]
      exact bytes_of_wordAt (he.rt.2.2.2.2.1.1 _ hl).1 i hi8
    have t0 : (".LCPI195_0", wordsBytes [0, 1, 2, 3]) ∈ placeValueTables := List.mem_cons_self
    have t1 : (".LCPI195_1", wordsBytes [56]) ∈ placeValueTables :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have t2 : (".LCPI195_2", wordsBytes [32]) ∈ placeValueTables :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have t3 : (".LCPI195_3", wordsBytes [255]) ∈ placeValueTables :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have t4 : (".LCPI195_4", wordsBytes [16]) ∈ placeValueTables :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    have t5 : (".LCPI195_5", wordsBytes [4]) ∈ placeValueTables :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact got _ hmal 3 (hbase 3 (gotAddr "malloc") 8 rfl) hi
    · exact got _ hmcp 4 (hbase 4 (gotAddr "memcpy") 8 rfl) hi
    · exact got _ hfree 5 (hbase 5 (gotAddr "free") 8 rfl) hi
    · exact pw _ _ t0 6 (hbase 6 (addrOf ".LCPI195_0") 32 rfl) 0 (by decide) 0 rfl i hi
    · exact pw _ _ t0 6 (hbase 6 (addrOf ".LCPI195_0") 32 rfl) 1 (by decide) 1 rfl i hi
    · exact pw _ _ t0 6 (hbase 6 (addrOf ".LCPI195_0") 32 rfl) 2 (by decide) 2 rfl i hi
    · exact pw _ _ t0 6 (hbase 6 (addrOf ".LCPI195_0") 32 rfl) 3 (by decide) 3 rfl i hi
    · exact pw _ _ t1 7 (hbase 7 (addrOf ".LCPI195_1") 8 rfl) 0 (by decide) 56 rfl i hi
    · exact pw _ _ t2 8 (hbase 8 (addrOf ".LCPI195_2") 8 rfl) 0 (by decide) 32 rfl i hi
    · exact pw _ _ t3 9 (hbase 9 (addrOf ".LCPI195_3") 8 rfl) 0 (by decide) 255 rfl i hi
    · exact pw _ _ t4 10 (hbase 10 (addrOf ".LCPI195_4") 8 rfl) 0 (by decide) 16 rfl i hi
    · exact pw _ _ t5 11 (hbase 11 (addrOf ".LCPI195_5") 8 rfl) 0 (by decide) 4 rfl i hi

omit [Host] in
/-- `entryC`'s registers: R8 and RDX the cell's literals, the others `entry0`'s. -/
theorem entryC_reg (n : Nat) (r : Reg64) :
    (entryC n).S.reg r = if r = .r8 then some (.lit (2 * n)) else if r = .rdx then
      some (.lit (nOf n)) else entry0.S.reg r := by
  cases r <;> rfl

/-- **The entry's cut for the cell holds at the entry.** -/
theorem entry_at (he : Entry c) :
    At2 k c.m0 fsz (Out c) noH (entryC c.cc.val) (Pe c) (entryG c.m0 fsz labs)
      ⟨c.m0, Host.addrOf k⟩ (rtRel c.σ.own) := by
  have h := entry_at0 (k := k) he
  refine { h with m := { h.m with regs := fun r v hv => ?_ } }
  rw [entryC_reg] at hv
  by_cases h8r : r = .r8
  · subst h8r
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hv
    cases Option.some.inj hv
    show reg c.m0 .r8 = BitVec.ofNat 64 (2 * c.cc.val)
    rw [← he.r8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · by_cases hdx : r = .rdx
    · subst hdx
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
        ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hv
      cases Option.some.inj hv
      show reg c.m0 .rdx = BitVec.ofNat 64 c.n
      rw [← he.len, ← he.rdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h8r), ite_eq_right_of_eq_false _ _ (eq_false hdx)] at hv
      exact h.m.regs r v hv

/-! ## The entry's step -/

/-- **The entry's step**: `malloc(16 n)`, its return at `allocA`. -/
theorem entry_step (hE : c.E.Ok) (hbud : c.E.rt.budget ≤ c.S) (hp : Placed code k) (he : Entry c) (w : WalkSet c.cc.val)
    (hnext : ∀ g st, At2 k c.m0 fsz (Out c) noH (allocA c.cc.val) (Pa c) g st (rtRel c.σ.own) → Goal c st)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz (Out c) noH (entryC c.cc.val) (Pe c) g st (rtRel c.σ.own)) : Goal c st := by
  have hd : st.data = c.m0 := hA.p
  obtain ⟨hok, hcv, hrsp, hrdi, -⟩ := w.ok
  have hrs : (entryC c.cc.val).rs = baseRs ++ [] := rfl
  have hlab : (entryC c.cc.val).labels = baseLabels := rfl
  obtain ⟨h17, -, -, -, -, -, h21, -⟩ := cut_ghosts hrs hlab hA
  set E := (entryC c.cc.val).envAt k g st.data with hV
  have hrt0 : RtNow c c.σ [] st.data := hd ▸ he.rtNow
  have hdf : E.df = false := by rw [hV, ← he.df, ← hd]; rfl
  have hn := nOf_le c.cc
  have hin := cut_in hE he hrs hlab rfl hA hrt0 (fun _ h => nomatch h) (by simp [entryC, entry0, Cut2.entry, dirtyAll])
  refine At2.walkE hE hp hA hin w.hE ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb : rspOf st1.data = c.base := by
    rw [rsp_of hrs hA hm hrsp]; exact BitVec.add_zero _
  have hk1 : KeptOff c.σ.own c.m0.dmem st1.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hrt1 : RtNow c c.σ [] st1.data :=
    RtNow.leaf hA hrt0 hm (callOk2_within hok) (frame_writes he hrs hA hrt0)
  have hrdi' : (reg st1.data .rdi).toNat = c.blk := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi _ hrdi]
    show (BitVec.ofNat 64 (16 * nOf c.cc.val)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine Eventually.bindR (At2.callR hA hm hpc (hE.mallocFn hbud c.σ).spec
    ⟨⟨he.rtPre_call hrt1 hb hk1, by rw [hrdi']; simp only [Call.blk, Call.n]; omega,
      (by call_rule hm.df.trans hdf)⟩, fun q hq => he.pin.stk q (he.scratch_sub hb hq)⟩ rfl
    (σ := []) (res := [(.rax, 30)]) (resM := []) (p := 12) (lim := lim0) (clim := []) (cp := [])
    (H' := noH) (P' := Pa c) (Rc := rtFoot c c.σ st1.data (fun _ ↦ False)) hok
    fun st2 ⟨⟨σ', hal⟩, hdf2⟩ => ?_) fun st2 h => hnext _ _ h
  rw [hrdi'] at hal
  have hg30 : gC [] [(.rax, 30)] [] E st2.data 30 = reg st2.data .rax := by simp [gC]
  have hg21 : gC [] [(.rax, 30)] [] E st2.data 21 = g 21 := gC_keep (by decide) rfl
  refine ⟨callEff_regs he hrt1 hb hk1 (fun _ h => h.elim) (fun _ _ _ _ h => h)
      hal.1.2.2.2.1 hal.1.1.2 hal.1.1.1
      (regsOk_base he hrs hlab hA [] fun r hr b n hb' => by
        change ((entryC c.cc.val).regions g)[r]? = _ at hb'
        rw [Cut.regions_get, hrs, List.append_nil,
          List.getElem?_eq_none (by rw [baseRs_len]; omega)] at hb'
        cases hb')
      (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)),
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
    bounds_ok he (by rw [base6 (B := allocA c.cc.val) (more := []) rfl, hg21, h21]),
    fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) hcv h)) (fun h => h.elim),
    ⟨hdf2, σ', ?_⟩⟩
  rw [hg30]
  rcases hal.2.1 with ⟨h0, hlive⟩ | ⟨h0, hH, -, hlive⟩
  · exact .inl ⟨h0, RtNow.same hrt1 hk1 (fun _ h => h.elim) hal.1 hlive.1 hal.2.2, hlive.2⟩
  · exact .inr ⟨h0, RtNow.alloc he hrt1 hk1 hal.1 hH hlive hal.2.2⟩

end

end ProverX64V3Clmul.Execute.PlaceValue
