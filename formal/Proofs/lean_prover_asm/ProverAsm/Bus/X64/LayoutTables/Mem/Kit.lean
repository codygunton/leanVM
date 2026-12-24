module

public import ProverAsm.Bus.X64.LayoutTables.Mem.Entry
public import ProverAsm.Bus.X64.LayoutTables.Arith.Kit
public import ProverAsm.Bus.X64.LayoutTables.Recs.Malloc
public import ProverAsm.Bus.X64.LayoutTables.Recs.New
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec

/-!
# `Flushes::memory`: the steps every cut shares

The cut `c` at `memory`'s frame (`AtM`), the records it starts with (`r0`, `held_entry`), its blocks (`mk_blkIn`),
and from a cut: a leaf and a `malloc` (`a_mal`), a one-term form built inline made a record (`a_inline`), a
`constant` built inline made a record (`a_const`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Mem

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP blksAt formW formWr leafW keyW constW
  hasWord wroteLen inline_form inline_constE constNode constNode_blocks usize_has)
open ProverAsm.Bus.X64.LayoutTables.Arith (blkIn_mono blkIn_short)

set_option Elab.async false

@[expose] public section

/-- The cut `c` at the frame of `Flushes::memory`. -/
abbrev AtM [Host] (k S : Nat) (σ0 : RtState) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 208 (Out 208 [] σ0 S m0) (Hp σ0 m0) c P g st

/-- No record; the forms at the frame's 32, 80 and 128 of height `0` once they are records. -/
def r0 : GRecs := { ts := [], cl := [], buf := false, hz := [32, 80, 128] }

/-- **A cut's regions from 6 on are its blocks `bl` (base ghost, bytes), born.** -/
theorem mk_blkIn [Kraken.Labels] {c : Cut2} {bl : List (Nat × Nat)} (hrs : c.rs = rs0 ++ bl)
    (hborn : ∀ q < bl.length, 6 + q ∈ c.born) (hb6 : ∀ j ∈ c.born, 6 ≤ j) {g : Nat → BitVec 64}
    {L : List (BitVec 64 × Nat)} (hL : ∀ x ∈ blksAt bl g, x ∈ L) : BlkIn 6 c g L := by
  intro j hj' b sz hb
  have hj : 6 ≤ j := hj'.elim id (hb6 j)
  have hb' : ((rs0 ++ bl)[j]?).map (fun p => (g p.1, p.2)) = some (b, sz) := by
    rw [← hrs]; exact (Cut.regions_get c.toCut g j).symm.trans hb
  have hl6 : rs0.length = 6 := rfl
  rw [List.getElem?_append_right (by omega), hl6] at hb'
  obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.mp hb'
  refine ⟨?_, fun i hi => ⟨(b, sz), hL _ ?_, inRange_add hi⟩⟩
  · obtain ⟨q, rfl⟩ : ∃ q, j = 6 + q := ⟨j - 6, by omega⟩
    refine hborn q ?_
    rcases Nat.lt_or_ge q bl.length with h | h
    · exact h
    · rw [show 6 + q - 6 = q by omega, List.getElem?_eq_none h] at hp; cases hp
  · rw [← hpe]
    exact List.mem_map.mpr ⟨p, List.mem_of_getElem? hp, rfl⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fA : FormRs}
  {tA : Option Node} {vs : Vector FormRs 3} {tv : List (Option Node)} {m0 : MachineData}

/-- **The facts at the entry**: no record, no block. -/
theorem held_entry (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (g : Nat → BitVec 64) :
    Held rt σ0 m0 208 (fun _ => True) r0 [] g m0 := by
  have hpre := pre_rt h
  unfold Held
  refine ⟨h.1.2.1, trivial, fun x hx => by simp at hx, σ0,
    ⟨[], ⟨0, 8⟩, [], ⟨⟨⟨0, 8⟩, []⟩, ⟨⟨0, 8⟩, []⟩⟩, [], []⟩, ⟨⟨hpre.2.1, hpre.2.2.1, hpre.2.2.2.2.1⟩,
      fun _ h => .inl h⟩, ?_, fun x hx => ?_, ?_⟩
  · simp [GShape.blocks, Tables.tabsBlocks, r0]
  · simp [GShape.blocks, Tables.tabsBlocks, r0] at hx
  · exact ⟨⟨⟨rfl, fun i hi => by simp [r0] at hi⟩, rfl, fun i hi => by simp [r0] at hi⟩, fun h => by simp [r0] at h,
      fun f hf => by simp [r0] at hf, rfl, fun i hi => by simp [r0] at hi⟩

/-- **A leaf and `malloc(sz)`**, from a cut `A` (blocks `pad`, the regions from 6 on) to `B`: `HMal`, its result
ghost `j`, the ghosts' facts `P` becoming `Q`. -/
theorem a_mal (hmal : MallocSpec rt Sr) (hSr : Sr + 208 ≤ S) (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0)
    {A B : Cut2} (hAs : Std A = true) {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    (hBb : B.bounds = []) {P : (Nat → BitVec 64) → Prop} {r : GRecs}
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtM k S σ0 m0 A (Held rt σ0 m0 208 P r (padF g)) g st)
    (hbl : ∀ L, (∀ x ∈ padF g, x ∈ L) → BlkIn 6 A g L) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    {σs : List (Nat × Sym)} {j : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] A B p Sy lim [] [] = true) (hwo : WriteOk 6 [] A lim = true)
    (hcv : (A.dirty ++ lim ++ []).all (coveredP σs (exOf [(.rax, j)] []) A B 6) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {sz : Nat} (hrdi : Sy.reg .rdi = some (.lit sz)) (hsz : sz < 2 ^ 64)
    (h8 : 8 ≤ sz) (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn 208 r)
    (hj : ∀ d2, gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2, padF (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) = padF g)
    {Q : (Nat → BitVec 64) → Prop} (hP : ∀ d2, P g → Q (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', AtM k S σ0 m0 B (fun g' d => HMal rt σ0 m0 208 Q r (padF g') j sz g' d) g' st2) st1 := by
  have hC := ctx h (by omega)
  have hstd := (std_cut h hC hA hAs).regsOk
  have hF := Held.leaf hC hA hA.p hstd (hbl _ fun _ h => h) hm (callOk2_within hok) hwo hun hrec
  exact held_malloc hmal hC hSr hBl hBal hA hstd hm hpc hF
    (fun s _ => hbl _ fun x hx => List.mem_append_left _ hx) hok hcv hrsp
    (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; exact Nat.mod_eq_of_lt hsz) h8 hrec
    (fun d2 q hq => by rw [hBb] at hq; cases hq) hj hpad fun d2 => hP d2 hF.2.1

/-- **A one-term form built inline made a record**, from a cut `A` to `B`: the leaf writes the form at the frame's
`o`, its leaf in region `rl` and its key, the columns `ks`, in region `rk` (both blocks the code is filling); the
edge drops them, now the record's, of height `0`. -/
theorem a_inline (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hS : 208 ≤ S) {A B : Cut2}
    (hAs : Std A = true) {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = [])
    {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad pad0 : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtM k S σ0 m0 A (Held rt σ0 m0 208 P r pad) g st) (hbl : BlkIn 6 A g pad)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 [] A B p Sy lim = true)
    (hw : writesWithin Sy lim = true) (hwo : WriteOk 6 [] A lim = true)
    (hcv : (A.dirty ++ lim).all (coveredP [] [] A B 6) = true)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn 208 r)
    {o rk rl n : Nat} {bk bl : BitVec 64} (ho : o + 24 ≤ 216) (hbk : (A.regions g)[rk]? = some (bk, 8 * n))
    (hblr : (A.regions g)[rl]? = some (bl, 544)) (hn : n < 2 ^ 63) (hn0 : n ≠ 0) (hpk : (bk, 8 * n) ∈ pad)
    {ks : List Sym} (hks : ks.length = n)
    (hwr : (formW o rl ++ (leafW rl rk n).take 7 ++ keyW rk ks).all (hasWord A Sy) = true)
    (hlen : wroteLen Sy rl = true) (hp : pad.Perm ([(bl, 544), (bk, 8 * n)] ++ pad0)) :
    AtM k S σ0 m0 B (Held rt σ0 m0 208 P
      { r with fs := r.fs ++ [(o, .term (ks.map fun s => (s.eval (A.envAt k g st.data)).toNat) (eNew 1 0 0))] } pad0)
      g st' := by
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs).regsOk
  have hF := Held.leaf hC hA hA.p hstd hbl hm hw hwo hun hrec
  have hb0 := hstd.frame' (k := k) (d := st.data)
  obtain ⟨hbk0, hbk8⟩ := hF.2.2.1 _ hpk
  have hform := inline_form hA hm hb0 (o := o) ho (rk := rk) (rl := rl) (n := n) hbk hblr hn hbk0 hbk8 hks hwr hlen
  have hfb : formBlocks (some (Node.mk bl [(⟨n, bk⟩, ks.map fun s => (s.eval (A.envAt k g st.data)).toNat,
      eNew 1 0 0)] [])) = [(bl, 544), (bk, 8 * n)] := Term.leaf_blocks _ _ hn0 _
  -- its height `0`, the form's second word
  have hht : HeightsAt st'.data.dmem (off (frB 208 m0) o) 1 0 := fun i hi => by
    obtain rfl : i = 0 := by omega
    have hu := usize_has hA hm (List.all_eq_true.mp hwr ⟨0, o + 8, 8, .lit 0⟩
      (List.mem_append_left _ (List.mem_append_left _ (by simp [formW])))) hb0 (by show o + 8 + 8 ≤ 216; omega)
    refine ⟨0, ?_, le_refl _⟩
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hu
  have hF2 := hF.addForm (o := o) (by rw [hfb]; exact hp) hform (fun _ => hht)
  obtain ⟨-, -, -, σ, s, -, -, hnb, -⟩ := hA.p
  exact held_edge hBl hBal hA hnb (blkIn_mono hbl fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    (fun q hq => by rw [hBb] at hq; cases hq) hF2

/-- **A `constant(v)` built inline made a record**, from a cut `A` to `B`: the leaf writes the form at the frame's
`o` and its leaf in region `rl` (a block the code is filling), `v`'s limbs `l`; the edge, which may name ghosts
`σs`, drops it, now the record's. -/
theorem a_const (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hS : 208 ≤ S) {A B : Cut2}
    (hAs : Std A = true) {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = [])
    {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad pad0 : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtM k S σ0 m0 A (Held rt σ0 m0 208 P r pad) g st) (hbl : BlkIn 6 A g pad)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A B p Sy lim = true)
    (hw : writesWithin Sy lim = true) (hwo : WriteOk 6 [] A lim = true)
    (hcv : (A.dirty ++ lim).all (coveredP σs [] A B 6) = true)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn 208 r)
    {o rl : Nat} {bl : BitVec 64} (ho : o + 24 ≤ 216) (hblr : (A.regions g)[rl]? = some (bl, 544))
    (v : E) (l : Nat × Nat × Nat) (hl0 : (v.limb 0).lane.toNat = l.1) (hl1 : (v.limb 1).lane.toNat = l.2.1)
    (hl2 : (v.limb 2).lane.toNat = l.2.2)
    (hwr : (formWr 0 o rl ++ constW rl l).all (hasWord A Sy) = true) (hlen : wroteLen Sy rl = true)
    (hp : pad.Perm ([(bl, 544)] ++ pad0)) {Q : (Nat → BitVec 64) → Prop}
    (hQ : P g → Q (gOf σs (A.envAt k g st.data))) :
    AtM k S σ0 m0 B (Held rt σ0 m0 208 Q { r with fs := r.fs ++ [(o, constant v)] } pad0)
      (gOf σs (A.envAt k g st.data)) st' := by
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs).regsOk
  have hF := Held.leaf hC hA hA.p hstd hbl hm hw hwo hun hrec
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hform := inline_constE hA hm hb0 (o := o) (by omega) hblr v l hl0 hl1 hl2 hwr hlen
  -- its height `0`, the form's second word
  have hht : HeightsAt st'.data.dmem (off (frB 208 m0) o) 1 0 := fun i hi => by
    obtain rfl : i = 0 := by omega
    have hu := usize_has hA hm (List.all_eq_true.mp hwr ⟨0, o + 8, 8, .lit 0⟩
      (List.mem_append_left _ (by simp [formWr]))) hb0 (by show o + 8 + 8 ≤ 216; omega)
    refine ⟨0, ?_, le_refl _⟩
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hu
  have hF2 := hF.addForm (o := o) (by rw [constNode_blocks bl v]; exact hp) hform (fun _ => hht)
  obtain ⟨hdf, hP, hpk, σ, s, hrt, hperm, hnb, hat⟩ := hF2
  obtain ⟨-, -, -, σ1, s1, -, -, hnb1, -⟩ := hA.p
  exact held_edge hBl hBal hA hnb1 (blkIn_mono hbl fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    (fun q hq => by rw [hBb] at hq; cases hq) ⟨hdf, hQ hP, hpk, σ, s, hrt, hperm, hnb, hat⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Mem
