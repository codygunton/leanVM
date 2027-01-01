module

public import ProverAsm.Runtime.X64.Topology.KeptOff
public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.IoEnv
public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
public import ProverAsm.Runtime.X64.Topology.HashSet.Values
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The two callers of the file functions: their state between two walks

`fs::read_to_string` and `quota_v1`'s closure have the same shape: six pushed registers, RBP at the first of them, a
frame of `F` bytes, and one or two headers of 24 bytes of the caller's (`gs`) that they fill.

- `Ctx`: the entry. The function takes the blocks `take` and writes its stack, the headers and `IoG`.
- `St ex ws L`: the state between two walks, with the live blocks `L`, the words `ex` of the frame and
  `ws` of the headers.
- `St.go`, `St.go0`, `St.goS`: a walk, by its leaves (`Lf`): with any further regions, with none, with a GOT slot.
- `St.ioOk`, `St.fOut`, `St.gOut`, `St.blkC`: a callee's entry. `St.call`: its return. `St.free`, `St.ret`.
-/

namespace ProverAsm.Runtime.Topo.Inner

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome)

@[expose] public section

/-- The pushed registers of a frame of `F` bytes below the return address. -/
abbrev pu (F : Nat) : List (Reg64 × Nat) :=
  [(.rbx, F - 48), (.r12, F - 40), (.r13, F - 32), (.r14, F - 24), (.r15, F - 16), (.rbp, F - 8)]

/-- The headers' ranges. -/
abbrev hdr (gs : List (BitVec 64)) : List Blk := gs.map fun g ↦ (g, 24)

/-- The bytes the functions write besides their stack: the headers and the statics. -/
def Gs [Kraken.Labels] (gs : List (BitVec 64)) (p : BitVec 64) : Prop := (∃ g ∈ gs, InRange g 24 p) ∨ IoG p

/-- The functions' writes. -/
def Wr [Kraken.Labels] (S : Nat) (gs : List (BitVec 64)) (m0 : MachineData) (p : BitVec 64) : Prop :=
  scratch m0 S p ∨ Gs gs p

/-- **The entry.** -/
structure Ctx [Kraken.Labels] (rt : Runtime) (S F : Nat) (σ0 : RtState) (tb : BitVec 64) (take R : List Blk)
    (gs : List (BitVec 64)) (m0 : MachineData) : Prop where
  ok : CallOk rt S σ0 take m0
  live : σ0.live.Perm (take ++ R)
  keys : TopoKeys S σ0 tb m0
  off : ∀ p, InBlks take p → ¬ Named tb p
  hs : ∀ g ∈ gs, OutN σ0 S tb m0 g 24 ∧ OffB take g 24
  pw : gs.Pairwise fun a b ↦ Apart a 24 b 24
  hF : F ≤ S
  h48 : 48 ≤ F
  h16 : F % 16 = 0

/-- **The state between two walks**, RSP `d` above the frame's base. -/
structure St [Kraken.Labels] (rt : Runtime) (S F : Nat) (σ0 : RtState) (take R : List Blk) (gs : List (BitVec 64))
    (m0 : MachineData) (d : Nat) (σ : RtState) (L : List Blk) (ex : List (Nat × BitVec 64))
    (ws : List (Nat × Nat × BitVec 64)) (m : MachineData) : Prop where
  body : Body rt σ0 take (Wr S gs m0) R m0 σ L m
  frm : Fr F d ex (pu F) [] m0 m
  rbp : reg m .rbp = fr F m0 + BitVec.ofNat 64 (F - 8)
  wds : ∀ q ∈ ws, q.1 < gs.length ∧ q.2.1 + 8 ≤ 24 ∧
    WordAt m.dmem (gs.getD q.1 0 + BitVec.ofNat 64 q.2.1) 8 q.2.2.toNat

/-- The offsets of the frame's kept words. -/
abbrev kept (F : Nat) (ex : List (Nat × BitVec 64)) : List Nat := ex.map (·.1) ++ (pu F).map (·.2) ++ [F]

/-- The writes `lim` miss the kept words `ks` of region `r`, whose size is `F + 8`. -/
def missOk (F r : Nat) (ks : List Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  ks.all fun o ↦ decide (o ≤ F) && lim.all fun q ↦ q.1 != r || decide (q.2.2 ≤ o) || decide (o + 8 ≤ q.2.1)

/-- The writes `lim` miss the headers' kept words. -/
def missG (ws : List (Nat × Nat × BitVec 64)) (lim : List (Nat × Nat × Nat)) : Bool :=
  ws.all fun w ↦ lim.all fun q ↦ q.1 != w.1 + 1 || decide (q.2.2 ≤ w.2.1) || decide (w.2.1 + 8 ≤ q.2.1)

/-- **A callee's writes**: the pieces `fs` of the frame, the headers of index in `gi`, and `IoG`. -/
def CallG [Kraken.Labels] (F : Nat) (gs : List (BitVec 64)) (m0 : MachineData) (fs : List (Nat × Nat)) (gi : List Nat)
    (p : BitVec 64) : Prop :=
  (∃ q ∈ fs, InRange (fr F m0 + BitVec.ofNat 64 q.1) q.2 p) ∨
    (∃ i ∈ gi, i < gs.length ∧ InRange (gs.getD i 0) 24 p) ∨ IoG p

/-- The pieces `fs` are above a callee's return address, in the frame, and miss the kept words. -/
def fsOk (F : Nat) (ks : List Nat) (fs : List (Nat × Nat)) : Bool :=
  fs.all (fun q ↦ decide (8 ≤ q.1) && decide (q.1 + q.2 ≤ F + 8)) &&
    ks.all fun o ↦ decide (8 ≤ o) && decide (o ≤ F) && fs.all fun q ↦ decide (q.1 + q.2 ≤ o) || decide (o + 8 ≤ q.1)

/-- A symbol whose GOT slot the image facts give. -/
def Slot (l : Label) : Prop := l ∈ runtimeSyms ∨ l ∈ topoLibcSyms ∨ l ∈ hrkLibcSyms

/-- What a leaf of a walk gives. -/
structure Lf [Host] (rt : Runtime) (S F : Nat) (σ0 : RtState) (take R : List Blk) (gs : List (BitVec 64))
    (m0 : MachineData) (σ : RtState) (L : List Blk) (ex : List (Nat × BitVec 64)) (ws : List (Nat × Nat × BitVec 64))
    (env : Env) (k : Nat) (lim : List (Nat × Nat × Nat)) (m : MachineData) (lf : Leaf) (st : MachineState) : Prop where
  state : ∀ d : Nat, lf.S.reg .rsp = some (.ptr 0 (d : Int)) → lf.S.reg .rbp = some (.ptr 0 ((F - 8 : Nat) : Int)) →
    St rt S F σ0 take R gs m0 d σ L ex ws st.data
  hm : Match env lf.S st.data
  hc : CondsOk env lf.conds
  pc : lf.stop.Ok env k st
  same : SameOutside m.dmem st.data.dmem (InLim env lim)
  kept : Kept m.dmem st.data.dmem

/-- What a call's return gives: the directive after it and the state. -/
def Back [Host] (rt : Runtime) (S F k : Nat) (σ0 : RtState) (take R : List Blk) (gs : List (BitVec 64))
    (m0 : MachineData) (ex : List (Nat × BitVec 64)) (ws : List (Nat × Nat × BitVec 64)) (j : Nat) (L : List Blk)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + j) ∧ ∃ σ, St rt S F σ0 take R gs m0 8 σ L ex ws st.data

/-- A walk with no region but the frame and the `n` headers. -/
abbrev cut0 (F n : Nat) (regs : List (Reg64 × Sym)) : SState := wst ((F + 8) :: List.replicate n 24) [] regs

/-- A walk that calls through the GOT slot of `l`. -/
abbrev cutS (F n : Nat) (l : Label) (regs : List (Reg64 × Sym)) : SState :=
  wst ((F + 8) :: (List.replicate n 24 ++ [8])) [n + 1] regs [(gotLabel l, n + 1)] [⟨n + 1, 0, 8, .label l⟩]

end

/-- The sizes of a walk's regions, all literals. -/
macro "sizes" : tactic => `(tactic| first
  | exact ⟨rfl, trivial⟩ | exact ⟨rfl, rfl, trivial⟩ | exact ⟨rfl, rfl, rfl, trivial⟩
  | exact ⟨rfl, rfl, rfl, rfl, trivial⟩ | exact ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩)

public section

/-! ## The entry's facts -/

section
variable [Kraken.Labels] {rt : Runtime} {S F : Nat} {σ0 σ : RtState} {tb : BitVec 64} {take R L : List Blk}
  {gs : List (BitVec 64)} {m0 m m1 m2 : MachineData} {ex ex' : List (Nat × BitVec 64)}
  {ws ws' : List (Nat × Nat × BitVec 64)} {p g : BitVec 64}

theorem Ctx.pre (c : Ctx rt S F σ0 tb take R gs m0) : RtPre rt S σ0 m0 := c.ok.1.1

theorem Ctx.stk (c : Ctx rt S F σ0 tb take R gs m0) : StackOk m0 S := c.pre.1

theorem Ctx.scr (c : Ctx rt S F σ0 tb take R gs m0) (h : scratch m0 S p) : scratchRet m0 S p := by
  have h1 := c.stk.1
  have h2 := c.stk.2.1
  rw [scratch_iff h1] at h
  rw [scratchRet_iff h1 h2]
  omega

/-- A named byte is in no block of the function's. -/
theorem Ctx.named_zone (c : Ctx rt S F σ0 tb take R gs m0) (h : Named tb p) : ¬ Zone σ0 take m0 p := by
  obtain ⟨h1, -, h2⟩ := c.keys.named h
  rintro (hz | hz | hz)
  · exact h2 hz
  · exact not_isNone_of_isSome h1 hz
  · exact c.off p hz h

/-- A header's byte neither. -/
theorem Ctx.hdr_zone (c : Ctx rt S F σ0 tb take R gs m0) (hg : g ∈ gs) (h : InRange g 24 p) :
    (m0.dmem.get? p).isSome ∧ ¬ Zone σ0 take m0 p := by
  obtain ⟨i, hi, rfl⟩ := inRange_off h
  obtain ⟨⟨⟨h1, -⟩, -⟩, h3⟩ := c.hs g hg
  refine ⟨h1.1 i hi, ?_⟩
  rintro (hz | hz | hz)
  · exact (h1.2.2 i hi).1 hz
  · exact not_isNone_of_isSome (h1.1 i hi) hz
  · exact h3 i hi hz

/-- **The bytes the function writes** are its own to write. -/
theorem Ctx.wr (c : Ctx rt S F σ0 tb take R gs m0) : WrOk σ0 take m0 (Wr S gs m0) := by
  refine ⟨fun p hp ↦ ?_, fun l hl i hi hp ↦ ?_⟩
  · rcases hp with hp | ⟨g, hg, hp⟩ | hp
    · exact ⟨stackOk_mapped c.stk (c.scr hp), zone_off_stack c.pre c.ok.2.2 (c.scr hp)⟩
    · exact c.hdr_zone hg hp
    · have hn := (IoG.statics (tb := tb) hp).named
      exact ⟨(c.keys.named hn).1, c.named_zone hn⟩
  · rcases hp with hp | ⟨g, hg, hp⟩ | hp | hp
    · exact c.pre.2.2.2.2.2 l hl i hi (c.scr hp)
    · exact (c.hs g hg).1.1.2 l hl i hi hp
    · exact c.keys.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 ((Kraken.label! hrkOsFunctions).toBitVec, 8) (by simp [hrkWrites]) l hl
        i hi hp
    · exact (c.keys.2.2.2.2.2.2.1.1 _ (show (addrOf statxStateLabel, 1) ∈ stdStatics tb by simp [stdStatics])).2.2 l
        hl i hi hp

/-- What the function writes of the named bytes is `IoG`. -/
theorem Ctx.wr_named (c : Ctx rt S F σ0 tb take R gs m0) (h : Wr S gs m0 p) :
    scratch m0 S p ∨ ¬ Named tb p ∨ IoG p := h.imp id fun h ↦ h.imp (fun ⟨g, hg, h⟩ ↦ by
  obtain ⟨i, hi, rfl⟩ := inRange_off h
  exact (c.hs g hg).1.2 i hi) id

/-! ## Regions -/

/-- A header, as a walk's range. -/
theorem Ctx.hdr_win (c : Ctx rt S F σ0 tb take R gs m0) (hk : KeptOff (Zone σ0 take m0) m0.dmem m.dmem) (hg : g ∈ gs) :
    Win S m0 m (g, 24) := caller_kept hk (c.hs g hg).1.1.1 (c.hs g hg).2 (Nat.succ_pos _)

/-- **A range that a walk only reads**: readable, off the stack and the headers. -/
@[expose] def RdOk (S : Nat) (gs : List (BitVec 64)) (m0 m : MachineData) (r : Blk) : Prop :=
  Win S m0 m r ∧ ∀ g ∈ gs, Apart g 24 r.1 r.2

/-- The caller's bytes, or a block's, given by what they are not. -/
theorem Ctx.rd_of (c : Ctx rt S F σ0 tb take R gs m0) {r : Blk} (h0 : 0 < r.2) (hm : Mapped m.dmem r.1 r.2)
    (hn : NoWrap r.1 r.2) (h : ∀ i < r.2, ¬ scratchRet m0 S (r.1 + BitVec.ofNat 64 i) ∧
      ∀ g ∈ gs, ¬ InRange g 24 (r.1 + BitVec.ofNat 64 i)) : RdOk S gs m0 m r :=
  ⟨⟨h0, hm, hn, fun i hi ↦ (h i hi).1⟩, fun g hg ↦
    (apart_of_off h0 (Nat.succ_pos _) hn (c.hs g hg).1.1.1.2.1 fun i hi ↦ (h i hi).2 g hg).symm⟩

/-- Bytes of a block. -/
theorem Ctx.rd_zone (c : Ctx rt S F σ0 tb take R gs m0) {r : Blk} (h0 : 0 < r.2) (hm : Mapped m.dmem r.1 r.2)
    (hn : NoWrap r.1 r.2) (h : ∀ i < r.2, Zone σ0 take m0 (r.1 + BitVec.ofNat 64 i)) : RdOk S gs m0 m r :=
  c.rd_of h0 hm hn fun i hi ↦ ⟨fun hs ↦ zone_off_stack c.pre c.ok.2.2 hs (h i hi),
    fun _ hg hp ↦ (c.hdr_zone hg hp).2 (h i hi)⟩

/-- A named region. -/
theorem Ctx.rd_named (c : Ctx rt S F σ0 tb take R gs m0) (hk : KeptOff (Zone σ0 take m0) m0.dmem m.dmem) {r : Blk} (h0 : 0 < r.2)
    (hn : NoWrap r.1 r.2) (h : ∀ i < r.2, Named tb (r.1 + BitVec.ofNat 64 i)) : RdOk S gs m0 m r :=
  c.rd_of h0 (fun i hi ↦ hk _ (c.named_zone (h i hi)) (c.keys.named (h i hi)).1) hn fun i hi ↦ ⟨(c.keys.named (h i hi)).2.1, fun g hg hp ↦ by
    obtain ⟨j, hj, he⟩ := inRange_off hp
    exact (c.hs g hg).1.2 j hj (he ▸ h i hi)⟩

/-- A named region, by its list. -/
theorem Ctx.img_named (c : Ctx rt S F σ0 tb take R gs m0) {r : Blk} (hr : r ∈ topoImageReads ∨ r ∈ hrkRegions) :
    NoWrap r.1 r.2 ∧ ∀ i < r.2, Named tb (r.1 + BitVec.ofNat 64 i) := by
  rcases hr with hr | hr
  · have h := (c.keys.2.2.2.2.2.2.2.1 r hr).2.1
    exact ⟨h, fun i hi ↦ .inl ⟨r, hr, Hrk.inRange_at h hi⟩⟩
  · have h := (c.keys.2.2.2.2.2.1.2.2.2.2.2.2.1 r hr).1
    exact ⟨h, fun i hi ↦ .inr (.inl ⟨r, hr, Hrk.inRange_at h hi⟩)⟩

/-- **A word of a region that is only read** is there throughout. -/
theorem Ctx.img_word (c : Ctx rt S F σ0 tb take R gs m0) (hB : Body rt σ0 take (Wr S gs m0) R m0 σ L m) {r : Blk}
    (hr : r ∈ topoImageReads ∨ r ∈ hrkReads) {o n v : Nat} (ho : o + n ≤ r.2)
    (hw : WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) n v) : WordAt m.dmem (r.1 + BitVec.ofNat 64 o) n v := by
  obtain ⟨h1, h2⟩ := c.img_named (hr.imp id hrkRegions_read)
  have hin : ∀ i < n, r.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i = r.1 + BitVec.ofNat 64 (o + i) :=
    fun i _ ↦ addr_add _ _ _
  refine hB.word hw (fun i hi ↦ by rw [hin i hi]; exact c.named_zone (h2 _ (by omega))) fun i hi hp ↦ ?_
  rw [hin i hi] at hp
  have hn := h2 (o + i) (by omega)
  rcases c.wr_named hp with h | h | h
  · exact (c.keys.named hn).2.1 (c.scr h)
  · exact h hn
  · exact c.keys.read_static (hr.imp (fun h ↦ ⟨r, h, Hrk.inRange_at h1 (by omega)⟩)
      fun h ↦ ⟨r, h, Hrk.inRange_at h1 (by omega)⟩) (IoG.statics h)

/-- **A GOT slot**: a range only read, holding its function's address. -/
theorem Ctx.slot (c : Ctx rt S F σ0 tb take R gs m0) (hB : Body rt σ0 take (Wr S gs m0) R m0 σ L m) {l : Label}
    (hl : Slot l) : RdOk S gs m0 m (gotAddr l, 8) ∧
      WordAt m.dmem (gotAddr l + BitVec.ofNat 64 0) 8 (Kraken.label! l).toBitVec.toNat := by
  have e0 : gotAddr l + BitVec.ofNat 64 0 = gotAddr l := BitVec.add_zero _
  rcases hl with hl | hl | hl
  · refine ⟨⟨slot_win c.pre hB.at_ hl, fun g hg ↦ slot_apart c.pre (c.hs g hg).1.1 (Nat.succ_pos _) hl⟩, ?_⟩
    rw [e0]
    exact (hB.at_.2.2.1 l hl).1
  · have hr := topoReads_got (List.mem_append_left _ hl)
    obtain ⟨h1, h2⟩ := c.img_named (.inl hr)
    refine ⟨c.rd_named hB.kept (Nat.succ_pos _) h1 h2, c.img_word hB (.inl hr) (Nat.le_refl 8) ?_⟩
    rw [e0]
    exact c.keys.2.2.2.2.2.2.2.2.1 l hl
  · have hr := hrkReads_sym hl
    obtain ⟨h1, h2⟩ := c.img_named (.inr (hrkRegions_read hr))
    refine ⟨c.rd_named hB.kept (Nat.succ_pos _) h1 h2, c.img_word hB (.inr hr) (Nat.le_refl 8) ?_⟩
    rw [e0]
    exact c.keys.2.2.2.2.2.1.2.2.2.1.1 l hl

end

/-! ## A walk -/

section
variable [Kraken.Labels] {rt : Runtime} {S F : Nat} {σ0 σ : RtState} {tb : BitVec 64} {take R L : List Blk}
  {gs : List (BitVec 64)} {m0 m m1 m2 : MachineData} {ex ex' : List (Nat × BitVec 64)}
  {ws ws' : List (Nat × Nat × BitVec 64)} {Xs Rs : List Blk} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}

omit [Kraken.Labels] in
theorem mem_kept {q : Nat × BitVec 64} (hq : q ∈ ex ++ svOf F m0 (pu F)) : q.1 ∈ kept F ex := by
  simp only [svOf, List.mem_append, List.mem_map, List.mem_singleton] at hq
  simp only [kept, List.mem_append, List.mem_map, List.mem_singleton]
  rcases hq with hq | ⟨x, hx, rfl⟩ | rfl
  · exact .inl (.inl ⟨q, hq, rfl⟩)
  · exact .inl (.inr ⟨x, hx, rfl⟩)
  · exact .inr rfl

omit [Kraken.Labels] in
/-- A region of a walk's writes. -/
theorem lim_ws {Ws : List Blk} (hlo : limOk F (Ws.map (·.2)) lim = true) {q : Nat × Nat × Nat} (hq : q ∈ lim)
    {b : BitVec 64} {sz : Nat} (hb : (wenv F m0 Ws Rs m ret).regions[q.1]? = some (b, sz)) :
    (q.1 = 0 ∧ b = fr F m0 ∧ q.2.2 ≤ F) ∨
      ∃ n, q.1 = n + 1 ∧ ∃ h : n < Ws.length, Ws[n] = (b, sz) ∧ q.2.2 ≤ sz := by
  have h7 := List.all_eq_true.mp hlo q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.length_map] at h7
  rcases h7 with ⟨h7, h8⟩ | ⟨⟨h7, h8⟩, h9⟩
  · rw [h7] at hb
    have hb' : some (fr F m0, F + 8) = some (b, sz) := hb
    cases hb'
    exact .inl ⟨h7, rfl, h8⟩
  · obtain ⟨n, hn⟩ : ∃ n, q.1 = n + 1 := ⟨q.1 - 1, by omega⟩
    rw [hn] at hb h9
    have hb' : (Ws ++ Rs)[n]? = some (b, sz) := hb
    have hlt : n < Ws.length := by omega
    rw [List.getElem?_append_left hlt] at hb'
    obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp hb'
    rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_map, hb', Option.map_some, Option.getD_some] at h9
    exact .inr ⟨n, hn, hlt, he, h9⟩

/-- **A walk keeps the frame's words** that it misses. -/
theorem fr_miss {d d' : Nat} {Ws : List Blk} {S1 : SState} (h : Fr F d ex (pu F) [] m0 m) (h0 : StackOk m0 S)
    (hF : F ≤ S) (hW : ∀ w ∈ Ws, Win S m0 m w) (hm : Match (wenv F m0 Ws Rs m ret) S1 m1)
    (hs : SameOutside m.dmem m1.dmem (InLim (wenv F m0 Ws Rs m ret) lim)) (hlo : limOk F (Ws.map (·.2)) lim = true)
    (hms : missOk F 0 (kept F ex) lim = true) (h1 : S1.reg .rsp = some (.ptr 0 (d' : Int))) :
    Fr F d' ex (pu F) [] m0 m1 := by
  refine ⟨(hm.regs .rsp _ h1).trans (eval_ptr (sz := F + 8) rfl d'), fun q hq ↦ ?_, fun r hr ↦ (nomatch hr),
    hm.df.trans h.df⟩
  have h2 := List.all_eq_true.mp hms _ (mem_kept hq)
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h2
  obtain ⟨h2, h3⟩ := h2
  refine (h.saved q hq).of_agree fun i hi ↦ hs _ fun ⟨w, hw, b, sz, hb, h4, h5⟩ ↦ ?_
  rw [addr_add] at h4 h5
  have h6 := h3 w hw
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h6
  rcases lim_ws hlo hw hb with ⟨h7, rfl, -⟩ | ⟨n, hn, hlt, he, h7⟩
  · rw [fr_off h0 hF (o := q.1 + i) (by omega), fr_toNat h0 hF] at h4 h5
    omega
  · have hwin := hW _ (List.getElem_mem hlt)
    rw [he] at hwin
    exact win_off hwin (frame_scr h0 hF (i := q.1 + i) (by omega)) ⟨by simp only; omega, by simp only; omega⟩

/-- A byte of a header, as a number. -/
theorem Ctx.hdr_byte (c : Ctx rt S F σ0 tb take R gs m0) {n o : Nat} (hn : n < gs.length) (ho : o < 24) :
    (gs.getD n 0 + BitVec.ofNat 64 o).toNat = (gs.getD n 0).toNat + o ∧
      InRange (gs.getD n 0) 24 (gs.getD n 0 + BitVec.ofNat 64 o) ∧ gs.getD n 0 ∈ gs := by
  have hg : gs.getD n 0 ∈ gs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have h1 := (c.hs _ hg).1.1.1.2.1
  unfold NoWrap at h1
  exact ⟨toNat_add_of_lt (by omega), Hrk.inRange_at h1 ho, hg⟩

omit [Kraken.Labels] in
theorem hdr_get {n : Nat} (hn : n < gs.length) : (hdr gs ++ Xs)[n]? = some (gs.getD n 0, 24) := by
  rw [List.getElem?_append_left (by rw [List.length_map]; exact hn), List.getElem?_map, List.getElem?_eq_getElem hn,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.map_some, Option.getD_some]

/-- **A walk keeps the headers' words** that it misses. -/
theorem hdr_miss (c : Ctx rt S F σ0 tb take R gs m0) (hW : ∀ w ∈ hdr gs ++ Xs, Win S m0 m w)
    (hpw : (hdr gs ++ Xs).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)
    (h : ∀ q ∈ ws, q.1 < gs.length ∧ q.2.1 + 8 ≤ 24 ∧
      WordAt m.dmem (gs.getD q.1 0 + BitVec.ofNat 64 q.2.1) 8 q.2.2.toNat)
    (hs : SameOutside m.dmem m1.dmem (InLim (wenv F m0 (hdr gs ++ Xs) Rs m ret) lim))
    (hlo : limOk F ((hdr gs ++ Xs).map (·.2)) lim = true) (hms : missG ws lim = true) :
    ∀ q ∈ ws, q.1 < gs.length ∧ q.2.1 + 8 ≤ 24 ∧
      WordAt m1.dmem (gs.getD q.1 0 + BitVec.ofNat 64 q.2.1) 8 q.2.2.toNat := fun q hq ↦ by
  obtain ⟨h1, h2, h3⟩ := h q hq
  refine ⟨h1, h2, h3.of_agree fun i hi ↦ hs _ fun ⟨w, hw, b, sz, hb, h4, h5⟩ ↦ ?_⟩
  rw [addr_add] at h4 h5
  obtain ⟨e, hin, hg⟩ := c.hdr_byte h1 (o := q.2.1 + i) (by omega)
  have h6 := List.all_eq_true.mp (List.all_eq_true.mp hms q hq) w hw
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h6
  rcases lim_ws hlo hw hb with ⟨-, rfl, h7⟩ | ⟨n, hn, hlt, he, h7⟩
  · have hz := c.hdr_zone hg hin
    have hsc : scratchRet m0 S (gs.getD q.1 0 + BitVec.ofNat 64 (q.2.1 + i)) := by
      have h8 := c.stk.1
      have h9 := c.hF
      rw [fr_toNat c.stk c.hF] at h4 h5
      rw [scratchRet_iff c.stk.1 c.stk.2.1]
      omega
    exact ((c.hs _ hg).1.1.1.2.2 _ (show q.2.1 + i < 24 by omega)).2 hsc
  · have hi' : (hdr gs ++ Xs)[q.1]? = some (gs.getD q.1 0, 24) := hdr_get h1
    obtain ⟨hl', he'⟩ := List.getElem?_eq_some_iff.mp hi'
    by_cases hne : n = q.1
    · subst hne
      rw [he'] at he
      cases he
      omega
    · have hap : Apart b sz (gs.getD q.1 0) 24 := by
        rw [List.pairwise_iff_getElem] at hpw
        rcases Nat.lt_or_gt_of_ne hne with hlt' | hlt'
        · have := hpw n q.1 hlt hl' hlt'
          rwa [he, he'] at this
        · have := (hpw q.1 n hl' hlt hlt').symm
          rwa [he, he'] at this
      have hnw := (hW _ (List.getElem_mem hlt)).2.2.1
      rw [he] at hnw
      refine not_inRange_of_apart hnw (c.hs _ hg).1.1.1.2.1 hap ?_ hin
      rw [Sym.inRange_iff hnw]
      simp only
      omega

end

section
variable [Host] {rt : Runtime} {S F k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {take R L : List Blk}
  {gs : List (BitVec 64)} {m0 : MachineData} {ex ex' : List (Nat × BitVec 64)}
  {ws ws' : List (Nat × Nat × BitVec 64)} {code : List Directive} {jt : List (Nat × Nat)} {st : MachineState}

/-- **A walk** from a state of the body: the regions are the frame, the headers, the further written ranges `Xs` and the
read-only ranges `Rs`; `lim` its writes, which miss the words that are kept. -/
theorem St.go (h : St rt S F σ0 take R gs m0 8 σ L ex ws st.data) (c : Ctx rt S F σ0 tb take R gs m0)
    {cuts : List Nat} {i : Nat} {sizes ro : List Nat} {regs : List (Reg64 × Sym)}
    {labs : List (Label × Nat)} {kn : List Write} {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)}
    {lv : List Leaf} (hp : NativeRustcX64.Placed code k) (hw : run code jt cuts i (wst sizes ro regs labs kn al bd) = some lv)
    (Xs Rs : List Blk) (hpc : st.pc = Host.addrOf (k + i)) (j : Nat) (ex' : List (Nat × BitVec 64))
    (ws' : List (Nat × Nat × BitVec 64)) (lim : List (Nat × Nat × Nat))
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 =
      p.2.eval (wenv F m0 (hdr gs ++ Xs) Rs st.data (Host.addrOf (k + j)).toBitVec)) regs)
    (hX : ∀ x ∈ Xs, RdOk S gs m0 st.data x ∧ ∀ p, InRange x.1 x.2 p → Wr S gs m0 p ∨ InBlks L p)
    (hXp : Xs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)
    (hR : ∀ r ∈ Rs, RdOk S gs m0 st.data r ∧ ∀ x ∈ Xs, Apart x.1 x.2 r.1 r.2)
    (hl : AllOf (fun p ↦ (wenv F m0 (hdr gs ++ Xs) Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) labs)
    (hk : ∀ w ∈ kn, ∀ i < w.n, st.data.dmem.get? ((wenv F m0 (hdr gs ++ Xs) Rs st.data
      (Host.addrOf (k + j)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (wenv F m0 (hdr gs ++ Xs) Rs st.data (Host.addrOf (k + j)).toBitVec)) i))
    (ha : AllOf (fun p ↦ p.1.eval (wenv F m0 (hdr gs ++ Xs) Rs st.data (Host.addrOf (k + j)).toBitVec) =
      (wenv F m0 (hdr gs ++ Xs) Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hb : AllOf (fun p ↦ (p.1.eval (wenv F m0 (hdr gs ++ Xs) Rs st.data
      (Host.addrOf (k + j)).toBitVec)).toNat < p.2) bd)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', Lf rt S F σ0 take R gs m0 σ L ex' ws'
      (wenv F m0 (hdr gs ++ Xs) Rs st.data (Host.addrOf (k + j)).toBitVec) k lim st.data lf st' →
        Eventually (step1 Host.exe) Q st') lv)
    (hj : retsTo j lv = true := by decide +kernel)
    (hro : ro = List.range' ((hdr gs ++ Xs).length + 1) Rs.length := by rfl)
    (hsz : RegionsOk sizes ((fr F m0, F + 8) :: (hdr gs ++ Xs ++ Rs)) := by sizes)
    (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true := by decide +kernel)
    (hlo : limOk F ((hdr gs ++ Xs).map (·.2)) lim = true := by rfl)
    (hms : missOk F 0 (kept F ex') lim = true := by rfl) (hmg : missG ws' lim = true := by rfl)
    (hsub : ∀ q ∈ ex', q ∈ ex := by simp) (hsw : ∀ q ∈ ws', q ∈ ws := by simp) :
    Eventually (step1 Host.exe) Q st := by
  have hWw : ∀ w ∈ hdr gs ++ Xs, Win S m0 st.data w := fun w hw ↦ by
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
      exact c.hdr_win h.body.kept hg
    · exact (hX w hw).1.1
  have hpw : (hdr gs ++ Xs).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr c.pw, hXp, fun a ha b hb ↦ ?_⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    exact (hX b hb).1.2 g hg
  refine wstep (j := j) hp hw (wenv_wf c.stk c.hF (h.body.stack c.pre c.ok.2.2) (fun r hr ↦ ?_) hpw fun w hw r hr ↦ ?_) hpc hj hro hsz hr
    hl hk ha hb lim hlim fun lf hlf st' h' hk' hs ↦ mem_of_allOf cont hlf st' ?_
  · rcases List.mem_append.mp hr with hr | hr
    · exact hWw r hr
    · exact (hR r hr).1.1
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
      exact (hR r hr).1.2 g hg
    · exact (hR r hr).2 w hw
  obtain ⟨hm, hc, hpc'⟩ := h'
  refine ⟨fun d hd hbp ↦ ⟨?_, fr_miss (h.frm.sub hsub) c.stk c.hF hWw hm hs hlo hms hd,
    (hm.regs .rbp _ hbp).trans (eval_ptr (sz := F + 8) rfl (F - 8)),
    hdr_miss c hWw hpw (fun q hq ↦ h.wds q (hsw q hq)) hs hlo hmg⟩, hm, hc, hpc', hs, hk'⟩
  refine h.body.leaf c.wr c.stk c.hF hWw hk' hs hlo (Nat.le_refl _) (fun _ h ↦ .inl h) fun w hw p hp ↦ ?_
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
    exact .inl (.inr (.inl ⟨g, hg, hp⟩))
  · exact (hX w hw).2 p hp

/-- **A walk that reads and writes the frame and the headers only.** -/
theorem St.go0 (h : St rt S F σ0 take R gs m0 8 σ L ex ws st.data) (c : Ctx rt S F σ0 tb take R gs m0)
    {cuts : List Nat} {i n : Nat} {regs : List (Reg64 × Sym)} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jt cuts i (cut0 F n regs) = some lv) (hpc : st.pc = Host.addrOf (k + i)) (j : Nat)
    (ex' : List (Nat × BitVec 64)) (ws' : List (Nat × Nat × BitVec 64)) (lim : List (Nat × Nat × Nat))
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 =
      p.2.eval (wenv F m0 (hdr gs ++ []) [] st.data (Host.addrOf (k + j)).toBitVec)) regs)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', Lf rt S F σ0 take R gs m0 σ L ex' ws'
      (wenv F m0 (hdr gs ++ []) [] st.data (Host.addrOf (k + j)).toBitVec) k lim st.data lf st' →
        Eventually (step1 Host.exe) Q st') lv)
    (hj : retsTo j lv = true := by decide +kernel)
    (hsz : RegionsOk ((F + 8) :: List.replicate n 24) ((fr F m0, F + 8) :: (hdr gs ++ [] ++ [])) := by sizes)
    (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true := by decide +kernel)
    (hlo : limOk F ((hdr gs ++ ([] : List Blk)).map (·.2)) lim = true := by rfl)
    (hms : missOk F 0 (kept F ex') lim = true := by rfl) (hmg : missG ws' lim = true := by rfl)
    (hsub : ∀ q ∈ ex', q ∈ ex := by simp) (hsw : ∀ q ∈ ws', q ∈ ws := by simp) :
    Eventually (step1 Host.exe) Q st :=
  h.go c hp hw [] [] hpc j ex' ws' lim hr (fun _ h ↦ nomatch h) .nil (fun _ h ↦ nomatch h) trivial
    (fun _ h ↦ nomatch h) trivial trivial cont hj rfl hsz hlim hlo hms hmg hsub hsw

/-- **A walk that calls through a GOT slot.** -/
theorem St.goS (h : St rt S F σ0 take R gs m0 8 σ L ex ws st.data) (c : Ctx rt S F σ0 tb take R gs m0)
    {cuts : List Nat} {i n : Nat} {l : Label} {regs : List (Reg64 × Sym)} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jt cuts i (cutS F n l regs) = some lv) (hl : Slot l) (hn : n = gs.length)
    (hpc : st.pc = Host.addrOf (k + i)) (j : Nat)
    (ex' : List (Nat × BitVec 64)) (ws' : List (Nat × Nat × BitVec 64)) (lim : List (Nat × Nat × Nat))
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 =
      p.2.eval (wenv F m0 (hdr gs ++ []) [(gotAddr l, 8)] st.data (Host.addrOf (k + j)).toBitVec)) regs)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', Lf rt S F σ0 take R gs m0 σ L ex' ws'
      (wenv F m0 (hdr gs ++ []) [(gotAddr l, 8)] st.data (Host.addrOf (k + j)).toBitVec) k lim st.data lf st' →
        Eventually (step1 Host.exe) Q st') lv)
    (hj : retsTo j lv = true := by decide +kernel)
    (hsz : RegionsOk ((F + 8) :: (List.replicate n 24 ++ [8]))
      ((fr F m0, F + 8) :: (hdr gs ++ [] ++ [(gotAddr l, 8)])) := by sizes)
    (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true := by decide +kernel)
    (hlo : limOk F ((hdr gs ++ ([] : List Blk)).map (·.2)) lim = true := by rfl)
    (hms : missOk F 0 (kept F ex') lim = true := by rfl) (hmg : missG ws' lim = true := by rfl)
    (hsub : ∀ q ∈ ex', q ∈ ex := by simp) (hsw : ∀ q ∈ ws', q ∈ ws := by simp) :
    Eventually (step1 Host.exe) Q st := by
  subst hn
  obtain ⟨h1, h2⟩ := c.slot h.body hl
  have hbase : (wenv F m0 (hdr gs ++ []) [(gotAddr l, 8)] st.data (Host.addrOf (k + j)).toBitVec).base
      (gs.length + 1) = gotAddr l := by
    refine Env.base_eq (n := 8) ?_
    show (hdr gs ++ [] ++ [(gotAddr l, 8)])[gs.length]? = _
    rw [List.append_nil, List.getElem?_append_right (by rw [List.length_map]), List.length_map,
      Nat.sub_self]
    rfl
  refine h.go c hp hw [] [(gotAddr l, 8)] hpc j ex' ws' lim hr (fun _ h ↦ nomatch h) .nil (fun r hr ↦ ?_)
    ⟨hbase, trivial⟩ (fun w hw ↦ ?_) trivial trivial cont hj (by simp) hsz hlim hlo hms hmg hsub hsw
  · rw [List.mem_singleton] at hr
    subst hr
    exact ⟨h1, fun _ h ↦ nomatch h⟩
  · rw [List.mem_singleton] at hw
    subst hw
    rw [hbase]
    exact WordAt.bytes h2

end

/-! ## Words that a walk writes and loads -/

section
variable [Host] {rt : Runtime} {S F k n : Nat} {σ0 σ : RtState} {tb : BitVec 64} {take R L : List Blk}
  {gs : List (BitVec 64)} {m0 m : MachineData} {ex : List (Nat × BitVec 64)} {ws : List (Nat × Nat × BitVec 64)}
  {Xs Rs : List Blk} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)} {lf : Leaf} {st : MachineState} {d : Nat}

/-- A word of the frame that the walk wrote. -/
theorem Lf.fw (h : Lf rt S F σ0 take R gs m0 σ L ex ws (wenv F m0 (hdr gs ++ Xs) Rs m ret) k lim m lf st) (o : Nat)
    (v : Sym) (n : Nat) (hv : (v.eval (wenv F m0 (hdr gs ++ Xs) Rs m ret)).toNat < 256 ^ n) (ho : o + n ≤ F + 8)
    (hw : ((List.range n).all fun i ↦ decide (findWrite 0 (o + i) lf.S.mem = some (v, i))) = true) :
    WordAt st.data.dmem (fr F m0 + BitVec.ofNat 64 o) n (v.eval (wenv F m0 (hdr gs ++ Xs) Rs m ret)).toNat :=
  word_written h.hm (r := 0) (b := fr F m0) (sz := F + 8) rfl ho
    (fun i hi ↦ of_decide_eq_true (List.all_eq_true.mp hw i (List.mem_range.mpr hi))) hv

/-- A word of a header that the walk wrote. -/
theorem Lf.gw (h : Lf rt S F σ0 take R gs m0 σ L ex ws (wenv F m0 (hdr gs ++ Xs) Rs m ret) k lim m lf st) (g o : Nat)
    (v : Sym) (hg : g < gs.length) (ho : o + 8 ≤ 24)
    (hw : ((List.range 8).all fun i ↦ decide (findWrite (g + 1) (o + i) lf.S.mem = some (v, i))) = true) :
    WordAt st.data.dmem (gs.getD g 0 + BitVec.ofNat 64 o) 8 (v.eval (wenv F m0 (hdr gs ++ Xs) Rs m ret)).toNat := by
  refine word_written h.hm (r := g + 1) (b := gs.getD g 0) (sz := 24) ?_ ho
    (fun i hi ↦ of_decide_eq_true (List.all_eq_true.mp hw i (List.mem_range.mpr hi)))
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  show (hdr gs ++ Xs ++ Rs)[g]? = _
  rw [List.append_assoc]
  exact hdr_get hg

omit [Host] in
/-- One more word of the frame. -/
theorem St.fadd [Kraken.Labels] (h : St rt S F σ0 take R gs m0 d σ L ex ws m) {o : Nat} {x : BitVec 64}
    (hw : WordAt m.dmem (fr F m0 + BitVec.ofNat 64 o) 8 x.toNat) :
    St rt S F σ0 take R gs m0 d σ L ((o, x) :: ex) ws m := ⟨h.body, h.frm.add hw, h.rbp, h.wds⟩

omit [Host] in
/-- One more word of a header. -/
theorem St.gadd [Kraken.Labels] (h : St rt S F σ0 take R gs m0 d σ L ex ws m) {g o : Nat} {x : BitVec 64}
    (hg : g < gs.length) (ho : o + 8 ≤ 24) (hw : WordAt m.dmem (gs.getD g 0 + BitVec.ofNat 64 o) 8 x.toNat) :
    St rt S F σ0 take R gs m0 d σ L ex ((g, o, x) :: ws) m :=
  ⟨h.body, h.frm, h.rbp, fun q hq ↦ by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hg, ho, hw⟩
    · exact h.wds q hq⟩

omit [Host] in
/-- Fewer words. -/
theorem St.sub [Kraken.Labels] (h : St rt S F σ0 take R gs m0 d σ L ex ws m) {ex' : List (Nat × BitVec 64)}
    {ws' : List (Nat × Nat × BitVec 64)} (h1 : ∀ q ∈ ex', q ∈ ex) (h2 : ∀ q ∈ ws', q ∈ ws) :
    St rt S F σ0 take R gs m0 d σ L ex' ws' m := ⟨h.body, h.frm.sub h1, h.rbp, fun q hq ↦ h.wds q (h2 q hq)⟩

omit [Host] in
/-- A word of the frame, as a walk loads it. -/
theorem St.fl [Kraken.Labels] (h : St rt S F σ0 take R gs m0 d σ L ex ws m) {o : Nat} {x : BitVec 64} (hq : (o, x) ∈ ex)
    {Ws Rs : List Blk} {ret : BitVec 64} : (Sym.load 0 o 8).eval (wenv F m0 Ws Rs m ret) = x :=
  h.frm.load (List.mem_append_left _ hq)

omit [Host] in
/-- A word of a header, as a walk loads it. -/
theorem St.gl [Kraken.Labels] (h : St rt S F σ0 take R gs m0 d σ L ex ws m) {g o : Nat} {x : BitVec 64}
    (hq : (g, o, x) ∈ ws) : (Sym.load (g + 1) o 8).eval (wenv F m0 (hdr gs ++ Xs) Rs m ret) = x := by
  obtain ⟨h1, -, h3⟩ := h.wds _ hq
  have hb : (wenv F m0 (hdr gs ++ Xs) Rs m ret).base (g + 1) = gs.getD g 0 := by
    refine Env.base_eq (n := 24) ?_
    show (hdr gs ++ Xs ++ Rs)[g]? = _
    rw [List.append_assoc]
    exact hdr_get h1
  rw [Sym.eval, load_word (congrArg (· + BitVec.ofNat 64 o) hb) h3, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A walk without further written ranges leaves the blocks' bytes.** -/
theorem Lf.blk (h : Lf rt S F σ0 take R gs m0 σ L ex ws (wenv F m0 (hdr gs ++ []) Rs m ret) k lim m lf st)
    (c : Ctx rt S F σ0 tb take R gs m0) (_hB : Body rt σ0 take (Wr S gs m0) R m0 σ L m)
    (hlo : limOk F ((hdr gs ++ ([] : List Blk)).map (·.2)) lim = true) {p : BitVec 64} (hp : Zone σ0 take m0 p) :
    st.data.dmem.get? p = m.dmem.get? p := h.same p fun h' ↦ by
  rcases inLim hlo h' with h' | ⟨w, hw, h'⟩
  · have h1 := c.stk.1
    have h2 := c.hF
    refine (c.wr.1 p (.inl ((scratch_iff h1).mpr ?_))).2 hp
    rw [fr_toNat c.stk c.hF] at h'
    omega
  · rw [List.append_nil] at hw
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
    exact (c.hdr_zone hg ((Sym.inRange_iff (c.hs g hg).1.1.1.2.1).mpr h')).2 hp

end

/-! ## A call -/

section
variable [Kraken.Labels] {rt : Runtime} {S S' F : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64}
  {take R L L' tk gv : List Blk} {gs : List (BitVec 64)} {m0 m m1 m2 : MachineData}
  {ex ex' : List (Nat × BitVec 64)} {ws ws' : List (Nat × Nat × BitVec 64)} {G : BitVec 64 → Prop}

theorem St.rsp0 (h : St rt S F σ0 take R gs m0 0 σ L ex ws m) : rspOf m = fr F m0 := h.frm.rsp0

/-- A callee's entry, with the blocks it takes. -/
theorem St.callOk (h : St rt S F σ0 take R gs m0 0 σ L ex ws m) (c : Ctx rt S F σ0 tb take R gs m0) (hS : F + S' ≤ S)
    (hL : L.Perm (tk ++ L')) : CallOk rt S' σ tk m := h.body.callOk c.ok h.rsp0 hS c.h16 h.frm.df hL

theorem St.call0 (h : St rt S F σ0 take R gs m0 0 σ L ex ws m) (c : Ctx rt S F σ0 tb take R gs m0) (hS : F + S' ≤ S) :
    CallOk rt S' σ [] m := h.callOk c hS (L' := L) (.refl _)

/-- A byte of the function's blocks is not named. -/
theorem St.blk_off (h : St rt S F σ0 take R gs m0 0 σ L ex ws m) (c : Ctx rt S F σ0 tb take R gs m0) {p : BitVec 64}
    (hp : InBlks L p) : ¬ Named tb p := fun hn ↦ c.named_zone hn (h.body.zone p hp)

/-- **A file function's entry.** -/
theorem St.ioOk (h : St rt S F σ0 take R gs m0 0 σ L ex ws m) (c : Ctx rt S F σ0 tb take R gs m0) (hS : F + S' ≤ S)
    (hL : L.Perm (tk ++ L')) : IoOk rt S' σ tb tk m := by
  have h1 := h.callOk c hS hL
  exact ⟨h1, h.body.keysIo c.pre c.keys c.off (fun p hp ↦ c.wr_named hp) h.rsp0 hS h1.1.2.2,
    fun p ⟨b, hb, hp⟩ ↦ h.blk_off c ⟨b, hL.mem_iff.mpr (List.mem_append_left _ hb), hp⟩⟩

/-- **Bytes of the frame** handed to a callee. -/
theorem St.fOut (h : St rt S F σ0 take R gs m0 0 σ L ex ws m) (c : Ctx rt S F σ0 tb take R gs m0) (hS : F + S' ≤ S)
    {o n : Nat} (h8 : 8 ≤ o) (hn : 0 < n) (ho : o + n ≤ F + 8) :
    OutN σ S' tb m (fr F m0 + BitVec.ofNat 64 o) n ∧ OffB L (fr F m0 + BitVec.ofNat 64 o) n := by
  obtain ⟨h1, h2⟩ := frame_out h.body c.pre c.ok.2.2 h.rsp0 hS h8 hn ho
  refine ⟨⟨h1, fun i hi hq ↦ (c.keys.named hq).2.1 ?_⟩, h2⟩
  rw [addr_add]
  exact frame_scr c.stk c.hF (by omega)

/-- **A header** handed to a callee. -/
theorem St.gOut (h : St rt S F σ0 take R gs m0 0 σ L ex ws m) (c : Ctx rt S F σ0 tb take R gs m0) (hS : F + S' ≤ S)
    {g : BitVec 64} (hg : g ∈ gs) : OutN σ S' tb m g 24 ∧ OffB L g 24 := by
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := c.hs g hg
  refine ⟨⟨⟨h.body.callerBytes c.pre h.rsp0 hS h1 h4, h2⟩, h3⟩, fun i hi hq ↦ ?_⟩
  exact (c.hdr_zone hg (Hrk.inRange_at h1.2.1 hi)).2 (h.body.zone _ hq)

/-- **Bytes of a block** handed to a callee. -/
theorem St.blkC (h : St rt S F σ0 take R gs m0 0 σ L ex ws m) (c : Ctx rt S F σ0 tb take R gs m0) (hS : F + S' ≤ S)
    {p : BitVec 64} {cap o n : Nat} (hb : (p, cap) ∈ L) (hn : o + n ≤ cap) :
    CallerBytes σ S' m (p + BitVec.ofNat 64 o) n := by
  obtain ⟨h1, h2, h3⟩ := h.body.blk c.pre c.ok.2.2 h.rsp0 hS hb
  have hc := (h.body.at_.2.1.2.2 _ (h.body.mem_live hb)).2.2.2.2.2
  simp only at hc
  refine ⟨fun i hi ↦ by rw [addr_add]; exact h1 _ (by omega), ?_, fun i hi ↦ by rw [addr_add]; exact h3 _ (by omega)⟩
  unfold NoWrap
  rw [toNat_add_of_lt (by omega)]
  omega

/-- A piece of the frame misses a kept word. -/
theorem fs_miss (c : Ctx rt S F σ0 tb take R gs m0) {fs : List (Nat × Nat)} {ks : List Nat} (hf : fsOk F ks fs = true)
    {o i : Nat} (ho : o ∈ ks) (hi : i < 8) {q : Nat × Nat} (hq : q ∈ fs) :
    ¬ InRange (fr F m0 + BitVec.ofNat 64 q.1) q.2 (fr F m0 + BitVec.ofNat 64 (o + i)) := by
  rw [fsOk, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hf
  have h1 := hf.1 q hq
  have h2 := hf.2 o ho
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h1 h2
  have h3 := h2.2 q hq
  have h4 := c.stk.2.1
  have h5 := c.stk.1
  have h6 := c.hF
  intro h
  rcases Nat.eq_zero_or_pos q.2 with h0 | h0
  · rw [h0] at h
    exact Nat.not_lt_zero _ h
  have e1 := fr_off c.stk c.hF (o := q.1) (by omega)
  have e2 := fr_off c.stk c.hF (o := o + i) (by omega)
  rw [Sym.inRange_iff (show NoWrap _ q.2 by unfold NoWrap; rw [e1]; omega), e1, e2] at h
  omega

/-- What a callee writes is the function's. -/
theorem callG_wr (c : Ctx rt S F σ0 tb take R gs m0) {fs : List (Nat × Nat)} {gi : List Nat} {ks : List Nat}
    (_hf : fsOk F ks fs = true) (hlt : fs.all (fun q ↦ decide (q.1 + q.2 ≤ F)) = true) {p : BitVec 64}
    (h : CallG F gs m0 fs gi p) : Wr S gs m0 p := by
  rcases h with ⟨q, hq, h⟩ | ⟨i, -, hi, h⟩ | h
  · have h1 := of_decide_eq_true (List.all_eq_true.mp hlt q hq)
    have h4 := c.stk.2.1
    have h5 := c.stk.1
    have h6 := c.hF
    obtain ⟨j, hj, rfl⟩ := inRange_off h
    refine .inl ((scratch_iff h5).mpr ?_)
    rw [addr_add, fr_off c.stk c.hF (by omega)]
    omega
  · exact .inr (.inl ⟨_, (c.hdr_byte hi (o := 0) (by decide)).2.2, h⟩)
  · exact .inr (.inr h)

/-- **A call's return**: the callee takes the blocks `tk` of `L`, gives `gv`, and writes `G`, which is in the pieces
`fs` of the frame, the headers `gi` and `IoG`, and misses the words that are kept. -/
theorem St.call (h : St rt S F σ0 take R gs m0 0 σ L ex ws m1) (c : Ctx rt S F σ0 tb take R gs m0) (hS : F + S' ≤ S)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (hr : rspOf m2 = rspOf m1 + 8#64) (hL : L.Perm (tk ++ L'))
    (fs : List (Nat × Nat)) (gi : List Nat) (hG : ∀ p, G p → CallG F gs m0 fs gi p) (ex' : List (Nat × BitVec 64))
    (ws' : List (Nat × Nat × BitVec 64)) (hf : fsOk F (kept F ex') fs = true := by rfl)
    (hlt : fs.all (fun q ↦ decide (q.1 + q.2 ≤ F)) = true := by rfl)
    (hgi : ws'.all (fun q ↦ !gi.contains q.1) = true := by rfl)
    (hsub : ∀ q ∈ ex', q ∈ ex := by simp) (hsw : ∀ q ∈ ws', q ∈ ws := by simp) :
    St rt S F σ0 take R gs m0 8 σ' (gv ++ L') ex' ws' m2 := by
  have htk : ∀ p, InBlks tk p → InBlks L p := fun p ⟨b, hb, hp⟩ ↦
    ⟨b, hL.mem_iff.mpr (List.mem_append_left _ hb), hp⟩
  have h1 := c.stk.1
  have hF := c.hF
  have hbt := fr_toNat c.stk c.hF
  have hscr : ∀ p, scratch m1 S' p → scratch m0 S p := fun p h' ↦ by
    rw [scratch_iff (by rw [h.rsp0, hbt]; omega), h.rsp0, hbt] at h'
    rw [scratch_iff h1]
    omega
  refine ⟨h.body.call e hL fun p hp ↦ hp.elim (fun h ↦ .inl (callG_wr c hf hlt (hG p h)))
      fun h' ↦ .inl (.inl (hscr p h')), ⟨by rw [hr, h.rsp0], fun q hq ↦ ?_, fun r hr ↦ (nomatch hr), e.df⟩,
    (e.post.1.1 .rbp rfl).trans h.rbp, fun q hq ↦ ?_⟩
  · have hq0 : q ∈ ex ++ svOf F m0 (pu F) := by
      rw [List.mem_append] at hq ⊢
      exact hq.imp (hsub q) id
    have hks := mem_kept hq
    have h2 := hf
    rw [fsOk, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h2
    have h3 := h2.2 _ hks
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    refine (h.frm.saved q hq0).of_agree fun i hi ↦ e.post.2.2.2.1 _ ?_
    rw [addr_add]
    have hsc := frame_scr c.stk c.hF (i := q.1 + i) (by omega)
    refine call_avoid h.body c.pre c.ok.2.2 h.rsp0 hS htk (by omega) (by omega) fun hg ↦ ?_
    rcases hG _ hg with ⟨x, hx, hg⟩ | ⟨j, -, hj, hg⟩ | hg
    · exact fs_miss c hf hks hi hx hg
    · have hm := (c.hdr_byte hj (o := 0) (by decide)).2.2
      obtain ⟨y, hy, he⟩ := inRange_off hg
      exact ((c.hs _ hm).1.1.1.2.2 y hy).2 (he ▸ hsc)
    · exact (c.keys.named (IoG.statics (tb := tb) hg).named).2.1 hsc
  · obtain ⟨h2, h3, h4⟩ := h.wds q (hsw q hq)
    refine ⟨h2, h3, h4.of_agree fun i hi ↦ e.post.2.2.2.1 _ ?_⟩
    rw [addr_add]
    obtain ⟨-, hin, hm⟩ := c.hdr_byte h2 (o := q.2.1 + i) (by omega)
    obtain ⟨hz1, hz2⟩ := c.hdr_zone hm hin
    have hns := ((c.hs _ hm).1.1.1.2.2 (q.2.1 + i) (by omega)).2
    rintro (h' | h' | (h' | h') | h')
    · exact hz2 (h.body.own _ h')
    · exact hns (c.scr (hscr _ h'))
    · rcases hG _ h' with ⟨x, hx, hg⟩ | ⟨j, hj, hj', hg⟩ | hg
      · have hx' : x.1 + x.2 ≤ F := of_decide_eq_true (List.all_eq_true.mp hlt x hx)
        obtain ⟨y, hy, he⟩ := inRange_off hg
        refine hns ?_
        rw [he, addr_add]
        exact frame_scr c.stk c.hF (by omega)
      · have hne : j ≠ q.1 := fun h ↦ by
          have h5 := List.all_eq_true.mp hgi q hq
          rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h5
          exact h5 (h ▸ hj)
        have hap : Apart (gs.getD j 0) 24 (gs.getD q.1 0) 24 := by
          have hpw := c.pw
          rw [List.pairwise_iff_getElem] at hpw
          have ej : gs.getD j 0 = gs[j] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
          have eq : gs.getD q.1 0 = gs[q.1] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
          rw [ej, eq]
          rcases Nat.lt_or_gt_of_ne hne with hlt' | hlt'
          · exact hpw j q.1 hj' h2 hlt'
          · exact (hpw q.1 j h2 hj' hlt').symm
        exact not_inRange_of_apart (c.hs _ (c.hdr_byte hj' (o := 0) (by decide)).2.2).1.1.1.2.1
          (c.hs _ hm).1.1.1.2.1 hap hg hin
      · exact (c.hs _ hm).1.2 _ (show q.2.1 + i < 24 by omega) (IoG.statics (tb := tb) hg).named
    · exact hz2 (h.body.zone _ (htk _ h'))
    · exact not_isNone_of_isSome (h.body.kept _ hz2 hz1) h'

/-- **A call leaves the bytes of the blocks** that it does not take. -/
theorem St.call_blk (h : St rt S F σ0 take R gs m0 0 σ L ex ws m1) (c : Ctx rt S F σ0 tb take R gs m0) (hS : F + S' ≤ S)
    (e : Eff rt S' σ σ' G tk gv m1 m2) {fs : List (Nat × Nat)} {gi : List Nat} (hG : ∀ p, G p → CallG F gs m0 fs gi p)
    {ks : List Nat} (hf : fsOk F ks fs = true) (hlt : fs.all (fun q ↦ decide (q.1 + q.2 ≤ F)) = true) {p : BitVec 64}
    (hp : InBlks L p) (hn : ¬ InBlks tk p) : m2.dmem.get? p = m1.dmem.get? p := by
  have hz := h.body.zone p hp
  obtain ⟨hm, ho⟩ := h.body.blk_byte hp
  refine e.post.2.2.2.1 p ?_
  rintro (h' | h' | (h' | h') | h')
  · exact ho h'
  · refine zone_off_stack c.pre c.ok.2.2 (c.scr ?_) hz
    have h1 := c.stk.1
    have hbt := fr_toNat c.stk c.hF
    rw [scratch_iff (by rw [h.rsp0, hbt]; omega), h.rsp0, hbt] at h'
    rw [scratch_iff h1]
    omega
  · exact (c.wr.1 p (callG_wr c hf hlt (hG p h'))).2 hz
  · exact hn h'
  · exact not_isNone_of_isSome hm h'

omit [Kraken.Labels] in
/-- A string through a change of memory elsewhere. -/
theorem _root_.ProverAsm.Runtime.Topo.StrAt.of_agree {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : StrAt d a n)
    (he : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : StrAt d' a n := by
  obtain ⟨cs, h1, h2⟩ := h
  exact ⟨cs, fun i hi ↦ (he i (h2 ▸ hi)).trans (h1 i hi), h2⟩

end

section
variable [Host] {rt : Runtime} {S S' F k j : Nat} {σ0 σ : RtState} {tb : BitVec 64} {take R L L' : List Blk}
  {gs : List (BitVec 64)} {m0 m : MachineData} {ex : List (Nat × BitVec 64)} {ws : List (Nat × Nat × BitVec 64)}
  {st : MachineState}

/-- A contract whose run may stop, from a state at its entry. -/
theorem stop_apply {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : TopoOrStop entry P Q) (hpc : st.pc = entry) (hP : P st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧
      Q st.data st'.data) ∨ TopoStop st') st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  exact h m hP

/-- `free` of one of the function's blocks. -/
theorem St.free (h : St rt S F σ0 take R gs m0 0 σ L ex ws st.data) (c : Ctx rt S F σ0 tb take R gs m0)
    (hf : FreeSpec rt S') (hS : F + S' ≤ S)
    (hpc : st.pc = Kraken.label! "free" ∧ retOf st.data = Host.addrOf (k + j)) {p : BitVec 64} {n : Nat}
    (hdi : reg st.data .rdi = p) (hL : L.Perm ([(p, n)] ++ L')) (hks : fsOk F (kept F ex) [] = true) :
    Eventually (step1 Host.exe) (fun st' ↦ Back rt S F k σ0 take R gs m0 ex ws j L' st' ∧
      ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) st := by
  have hm : (p, n) ∈ L := hL.mem_iff.mpr (List.mem_append_left _ (List.mem_singleton_self _))
  have hl := h.body.at_.2.1.2.2 _ (h.body.mem_live hm)
  refine (Spec.apply (hf σ n) hpc.1 ⟨⟨(h.call0 c hS).1.1, .inr ⟨by rw [hdi]; exact h.body.mem_live hm,
    by rw [hdi]; exact hl.1,
    by rw [hdi]; exact ⟨hl.2.1, fun i hi ↦ ((h.body.blk c.pre c.ok.2.2 h.rsp0 hS hm).2.2 i hi).2⟩⟩⟩, (by call_rule h.frm.df)⟩).mono fun st' ⟨h1, h2, h3, h4⟩ ↦ ?_
  obtain ⟨σ', e⟩ := Eff.of_free h3 (by rw [hdi]; exact hl.2.2.1) h4
  rw [hdi] at e
  exact ⟨⟨h1.trans hpc.2, σ', h.call c hS e h2 hL [] [] (fun _ h ↦ h.elim) ex ws hks rfl
    (List.all_eq_true.mpr fun _ _ ↦ rfl) (fun _ h ↦ h) fun _ h ↦ h⟩, e.post.1.1⟩

/-- A call that std does not repeat (`close`, `fstat64`). -/
theorem _root_.ProverAsm.Runtime.Topo.OncePost.toEff {G : BitVec 64 → Prop} {m m1 : MachineData}
    (h : OncePost rt S' σ G m m1) : ∃ σ', Eff rt S' σ σ' G [] [] m m1 := by
  obtain ⟨⟨σ', h1, h2, h3, h4⟩, h5⟩ := h
  exact ⟨σ', rtPost_mono h1 (fun _ h ↦ .inl h) fun _ h ↦ h.elim, fun p hp ↦ (h2 p hp).imp id .inl,
    fun R hR ↦ ⟨[], by rw [h3]; exact hR⟩, fun _ hb ↦ (nomatch hb), h4, h5, fun _ h ↦ .inl (h3 ▸ h)⟩

omit [Host] in
theorem pu_all (r : Reg64) (h : calleeSaved r = true) : r ∈ ([] : List Reg64) ∨ r ∈ (pu F).map (·.1) := by
  cases r <;> first
    | (cases h; done)
    | simp [pu]

/-- **The function's return**, from an epilogue's leaf: it gives the blocks `L`. -/
theorem St.ret (h : St rt S F σ0 take R gs m0 8 σ L ex ws m) (c : Ctx rt S F σ0 tb take R gs m0) {Rs : List Blk}
    {rt' : BitVec 64} {S1 : SState} {cs : List (SBool × Bool)} {ex' : List (Nat × BitVec 64)}
    {ws' : List (Nat × Nat × BitVec 64)} {lim : List (Nat × Nat × Nat)}
    (hf : Lf rt S F σ0 take R gs m0 σ L ex' ws' (wenv F m0 (hdr gs ++ []) Rs m rt') k lim m
      ⟨cs, S1, .ret (.load 0 F 8)⟩ st)
    (h1 : S1.reg .rsp = some (.ptr 0 ((F + 8 : Nat) : Int))) (hpo : poppedOk (pu F) S1 = true)
    (hlim : lim = []) {give : List Blk} (hg : L.Perm give) :
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Eff rt S σ0 σ (Gs gs) take give m0 st.data ∧
      ∀ p, st.data.dmem.get? p = m.dmem.get? p := by
  subst hlim
  obtain ⟨h2, h3, h4, h5⟩ := h.frm.back hf.hm h1 hpo rfl pu_all hf.pc
  have hs : SameOutside m.dmem st.data.dmem fun _ ↦ False := fun p _ ↦ hf.same p fun ⟨q, hq, _⟩ ↦ nomatch hq
  have hB := h.body.write c.wr hf.kept hs fun _ h ↦ h.elim
  exact ⟨h2, h3, hB.eff c.live hg (fun _ h ↦ h) h4 h5, fun p ↦ hs p id⟩

end

end

end ProverAsm.Runtime.Topo.Inner
