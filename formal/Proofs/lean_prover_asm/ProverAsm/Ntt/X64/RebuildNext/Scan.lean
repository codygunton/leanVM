module

public import ProverAsm.Ntt.X64.RebuildNext.Copy
public import ProverAsm.Ntt.X64.RebuildNext.Pre
public meta import ProverAsm.Ntt.X64.RebuildNext.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.OpeningsRebuildNext

/-!
# `next`, x86v3clmul: from the entry to the call of `malloc`

- `wEntry`, `wScan0`, `wScan`: the walks, their leaves checked by the kernel;
- `entry_at`: the entry's cut holds at the entry;
- `none_exit`: an empty slice returns `None`;
- `entry_edge`: else the scan's first state (`scan0`);
- `scan0_step`, `scan_step`: the scan, to the call of `malloc` (`malloc_call`), then `alloc_spec`;
- `entry_spec`: from the entry, the return or a stop.
-/

namespace ProverAsm.Ntt.X64.RebuildNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Contract.Commit.RebuildNext ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.OpeningsRebuildNext (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wScan0 := run code (jumpTable code) cuts scan0.i scan0.S
sym_walk wScan := run code (jumpTable code) cuts scan.i scan.S

/-- At the entry: the runtime's memory as at the entry. -/
def Pe (c : Call) : (Nat → BitVec 64) → MachineData → Prop := fun _ d => OwnSame c d

theorem usize_off0 {d : DataMem} {b : BitVec 64} {v : Nat} (h : UsizeAt d b v) :
    UsizeAt d (off b 0) v := by
  rwa [show off b 0 = b from BitVec.add_zero b]

section
variable [Host] {k : Nat}

/-- The base regions' ghosts at a cut: the frame, the result, the iterator, the GOT slot. -/
theorem base_ghosts {c : Call} {A : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st) (hlab : A.labels = [(gotLabel "malloc", 3)])
    (h3 : (A.envAt k g st.data).regions[3]? = some (g 18, 8)) :
    g 17 = c.base ∧ g 5 = c.out ∧ g 4 = c.it ∧ g 18 = gotAddr "malloc" := by
  refine ⟨hA.fixed.base_eq, hA.fixed.regs .rdi, hA.fixed.regs .rsi, ?_⟩
  have := hA.m.labels (gotLabel "malloc") 3 (by simp [Cut2.S, init, hlab])
  rwa [Env.base_eq h3] at this

/-- The entry's ghosts. -/
abbrev gE (c : Call) : Nat → BitVec 64 := entryG c.m0 frameSize (gotLabs ["malloc"])

theorem entry_regions (c : Call) :
    entry.regions (gE c) = [Rg.frame, .out, .it, .got].map (·.addr c) := by
  have g17 : gE c 17 = c.base := by unfold gE; rw [entryG_low (by decide)]; rfl
  have g5 : gE c 5 = c.out := by
    unfold gE; rw [entryG_low (by decide)]; exact fixedG_reg c.m0 _ .rdi
  have g4 : gE c 4 = c.it := by
    unfold gE; rw [entryG_low (by decide)]; exact fixedG_reg c.m0 _ .rsi
  have g18 : gE c 18 = gotAddr "malloc" := by
    unfold gE entryG
    rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]
    rfl
  show [(gE c 17, 88), (gE c 5, 48), (gE c 4, 48), (gE c 18, 8)] = _
  rw [g17, g5, g4, g18]
  rfl

/-- **The entry's cut holds at the entry.** -/
theorem entry_at {c : Call} (he : Entry c) :
    At2 k c.m0 frameSize (Out c) NoH entry (Pe c) (gE c) ⟨c.m0, Host.addrOf k⟩ := by
  have hro : ∀ r (h : r < 4), r ∈ [3] ↔ ([Rg.frame, .out, .it, .got][r]'h).rw = false := by
    decide
  have hok : ∀ x ∈ [Rg.frame, .out, .it, .got], x.Ok c := by simp [Rg.Ok]
  refine At2.entry2 (rest := [(Reg64.rdi.idx, 48), (Reg64.rsi.idx, 48)])
    (labs := gotLabs ["malloc"]) (lw := gotWords 2 ["malloc"]) (ret := 0) (ro := gotRo 2 1)
    (wf_roles he (entry_regions c) hro (by decide) hok rfl)
    (entryGot_words (rest := [(Reg64.rdi.idx, 48), (Reg64.rsi.idx, 48)]) (syms := ["malloc"])
      (ret := 0) fun _ hl _ hi => he.got.byte hl hi)
    (fun r b n hr i hi => ?_) fun _ _ => rfl
  change (entry.regions (gE c))[r]? = _ at hr
  rw [entry_regions c, List.getElem?_map] at hr
  cases h : [Rg.frame, .out, .it, .got][r]? with
  | none => rw [h] at hr; cases hr
  | some x =>
    rw [h] at hr
    have hx := Rg.clean he x (hok x (List.mem_of_getElem? h))
    have e : x.addr c = (b, n) := Option.some.inj hr
    rw [e] at hx
    exact hx.2.2 i hi

/-- A word of a region, loaded. -/
theorem load_of {env : Env} {r : Nat} {b : BitVec 64} {n o v : Nat}
    (hr : env.regions[r]? = some (b, n)) (hw : UsizeAt env.mem0 (off b o) v) :
    env.load r o 8 = BitVec.ofNat 64 v :=
  usize_load (by rw [Env.base_eq hr]; exact hw)

theorem it_frame {c : Call} (he : Entry c) : Apart c.it 48 c.base 88 :=
  he.apart_frame (he.rw_off (c.it, 48) (by simp [rwRegions])).1

/-- The entry's regions, at its ghosts. -/
theorem entry_env {c : Call} {g : Nat → BitVec 64} {st : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k c.m0 frameSize (Out c) NoH entry P g st) :
    (entry.envAt k g st.data).regions[0]? = some (c.base, 88) ∧
      (entry.envAt k g st.data).regions[1]? = some (c.out, 48) ∧
      (entry.envAt k g st.data).regions[2]? = some (c.it, 48) ∧
      (entry.envAt k g st.data).regions[3]? = some (gotAddr "malloc", 8) := by
  obtain ⟨h17, h5, h4, h18⟩ := base_ghosts hA rfl rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h17]; rfl
  · rw [← h5]; rfl
  · rw [← h4]; rfl
  · rw [← h18]; rfl

/-- **An empty slice**: `None`, the runtime as it was. -/
theorem none_exit {c : Call} (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) NoH entry (Pe c) g st)
    (hm : Match (entry.envAt k g st.data) wEntry.S0 st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (entry.envAt k g st.data)))
    (hlen : (entry.envAt k g st.data).load 2 8 8 = 0#64) : Done c st' := by
  obtain ⟨h0, h1, h2, h3⟩ := entry_env hA
  have hAd : ∀ q ∈ entry.dirty, q.1 = 0 ∧ q.2.2 ≤ 88 := by decide
  have hl := load_of h2 (keep_pre hA hAd h0 he.it_clean (it_frame he) (by decide) he.iter.2.1)
  rw [hlen] at hl
  have hlt : c.x.rest.length < 2 ^ 64 := he.iter.2.1.1
  have hrest : c.x.rest = [] := by
    apply List.eq_nil_of_length_eq_zero
    have := congrArg BitVec.toNat hl
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hlt] at this
    exact this.symm
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(0, 32, 80), (1, 24, 32)]) (by decide +kernel)
  have hlim : writesWithin wEntry.S0 [(0, 32, 80), (1, 24, 32)] = true := by decide +kernel
  have hown := own_leaf hA rfl hA.p hm hlim fun q hq b sz hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [h0] at hb; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb); decide
    · rw [h1] at hb; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb); decide
  have hfr := he.frame_clean.1
  have hoc := he.out_clean.1
  unfold NoWrap at hfr hoc
  refine ⟨e1, e2, c.σ, ⟨e3, c.rt.inv_frame c.σ _ _ he.inv fun p hp => hown p hp, he.liveApart,
    e4.mono fun a h => ?_, fun p hp => .inl hp⟩, ?_⟩
  · rcases h with ⟨q, hq, b, sz, hb, hb1, hb2⟩ | h | h | h
    · rw [show entry.dirty = [] from rfl] at hq
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [h0] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        simp only at hb1 hb2
        exact .inr (.inl (he.frame_scratch ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)))
      · rw [h1] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        simp only at hb1 hb2
        exact .inr (.inr (.inl (.inl (show InRange c.out 48 a from
          (inRange_iff (by omega)).mpr ⟨by omega, by omega⟩))))
    · exact h.elim
    · rcases he.out_scratch h with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  · rw [show firstRun c.g c.x.rest = [] by rw [hrest]; rfl]
    refine ⟨?_, rfl⟩
    have := written_word hm h1 (o := 24) (by decide) (v := .lit 18446744073709551615)
      (by decide +kernel)
    exact this

/-- **The entry**: an empty slice returns `None`; else the scan's first state. -/
theorem entry_step (hp : Placed code k) {c : Call} (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) NoH entry (Pe c) g st) :
    Eventually (step1 Host.exe) (fun st' => Done c st' ∨
      ∃ g', At2 k c.m0 frameSize (Out c) NoH scan0 (Pre c) g' st') st := by
  obtain ⟨h0, h1, h2, h3⟩ := entry_env hA
  obtain ⟨h17, h5, h4, h18⟩ := base_ghosts hA rfl rfl
  have hAd : ∀ q ∈ entry.dirty, q.1 = 0 ∧ q.2.2 ≤ 88 := by decide
  have hit : ∀ {o v}, o + 8 ≤ 48 → UsizeAt c.m0.dmem (off c.it o) v →
      (entry.envAt k g st.data).load 2 o 8 = BitVec.ofNat 64 v := fun ho hw =>
    load_of h2 (keep_pre hA hAd h0 he.it_clean (it_frame he) ho hw)
  obtain ⟨i0, i8, i16, i24, i32, i40, -⟩ := he.iter
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry (by walk_ret) ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self] at hc
    exact .done _ (.inl (none_exit he hA hm hpc (by simpa using hc.1)))
  · simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self] at hc
    have hne : (entry.envAt k g st.data).load 2 8 8 ≠ 0#64 := by simpa using hc.1
    rw [hit (by decide) i8] at hne
    have hlen1 : 1 ≤ c.len := by
      refine Nat.pos_of_ne_zero fun h => hne ?_
      simp only [Call.len] at h
      rw [h]
    have hkd : Kept c.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hlim : writesWithin wEntry.S1 [(0, 32, 80)] = true := by decide +kernel
    have hl : ∀ q ∈ [((0 : Nat), (32 : Nat), (80 : Nat))], q.1 = 0 ∧ q.2.2 ≤ 88 := by decide
    have hit' : ∀ {o v}, o + 8 ≤ 48 → UsizeAt c.m0.dmem (off c.it o) v →
        UsizeAt st'.data.dmem (off c.it o) v := fun ho hw =>
      keep_leaf hA hAd h0 hm hlim hl he.it_clean (it_frame he) ho hw
    let g' := gOf σEntry (entry.envAt k g st.data)
    have v19 : g' 19 = c.x.ptr := by
      show (entry.envAt k g st.data).load 2 0 8 = _
      rw [hit (by decide) (usize_off0 i0)]; simp
    have v20 : g' 20 = c.x.gp := by
      show (entry.envAt k g st.data).load 2 16 8 = _
      rw [hit (by decide) i16]; simp
    have v21 : g' 21 = c.x.gp2 := by
      show (entry.envAt k g st.data).load 2 32 8 = _
      rw [hit (by decide) i32]; simp
    have v22 : g' 22 = c.x.np := by
      show (entry.envAt k g st.data).load 2 24 8 = _
      rw [hit (by decide) i24]; simp
    have v23 : g' 23 = c.x.rp := by
      show (entry.envAt k g st.data).load 2 40 8 = _
      rw [hit (by decide) i40]; simp
    have v24 : g' 24 = BitVec.ofNat 64 c.len := by
      show (entry.envAt k g st.data).load 2 8 8 = _
      rw [hit (by decide) i8]
    have hreg : scan0.regions g' = preRoles.map (·.addr c) := by
      rw [regions_roles (A := scan0) (more := []) (g := g') rfl h17 h5 h4 h18 v19 v20 v21 v22 v23]
      simp
    have hro : ∀ r (h : r < preRoles.length), r ∈ scan0.ro ↔ preRoles[r].rw = false := by decide
    have hok : ∀ x ∈ preRoles, x.Ok c := by simp [preRoles, Rg.Ok]; omega
    have hB2 : (scan0.envAt k g' st'.data).regions[2]? = some (c.it, 48) := by
      show (scan0.regions g')[2]? = _
      rw [hreg]; rfl
    have hbl : ∀ {o v}, o + 8 ≤ 48 → UsizeAt c.m0.dmem (off c.it o) v →
        (scan0.envAt k g' st'.data).load 2 o 8 = BitVec.ofNat 64 v := fun ho hw =>
      load_of hB2 (hit' ho hw)
    refine .done _ (.inr ⟨g', hA.next hm hpc (B := scan0) (σ := σEntry) (p := 4)
      (lim := [(0, 32, 80)]) (by decide +kernel)
      (fresh_roles he hreg hro (by decide) hok rfl hkd 4) ?_ (fun q hq => by cases hq) ?_ ?_⟩)
    · intro q hq
      have hb : ∀ r, r < 9 → (scan0.envAt k g' st'.data).base r = ((preRoles.map (·.addr c))[r]?.map
          (·.1)).getD 0 := fun r _ => by
        show (((scan0.regions g')[r]?).map (·.1)).getD 0 = _
        rw [hreg]
      simp only [scan0, itAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hb _ (by decide)] <;>
        simp only [preRoles, List.map_cons, List.map_nil, Rg.addr, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.map_some, Option.getD_some, off]
      · show g' 19 = _; rw [v19]; simp
      · show (scan0.envAt k g' st'.data).load 2 16 8 = _; rw [hbl (by decide) i16]; simp
      · show (scan0.envAt k g' st'.data).load 2 32 8 = _; rw [hbl (by decide) i32]; simp
      · show (scan0.envAt k g' st'.data).load 2 24 8 = _; rw [hbl (by decide) i24]; simp
      · show (scan0.envAt k g' st'.data).load 2 40 8 = _; rw [hbl (by decide) i40]; simp
    · intro a h
      exact .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) (h.elim id False.elim))
    · exact ⟨v19, v20, v21, v22, v23, v24, hlen1, own_leaf hA rfl hA.p hm hlim fun q hq b sz hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        rw [h0] at hb; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb); decide⟩

example : entry.labels = [(gotLabel "malloc", 3)] := rfl
example : entry.dirty = [] ∧ entry.born = [] ∧ entry.ro = [3] := ⟨rfl, rfl, rfl⟩

end

end

end ProverAsm.Ntt.X64.RebuildNext
