module

public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Commit.X64.Finish.Kit
public import ProverAsm.Runtime.Hole

/-!
# A function that writes only its result, its frame and its own heap blocks

What the cut proofs of such a function share, for an `fsz`-byte frame entered from `m0` under `RtPre rt S σ0 m0`.

- `Hb`: a heap byte, the runtime's at the entry or not data memory then. The function's blocks lie there, so writes to
  them are the heap part of each cut (`AtH`). `Nb`: a byte in use at the entry, never a heap byte.
- `Run`: the runtime at `σ`, the direction flag clear, the hole left alone. `Run.leaf` carries it over a walk whose
  writes are none of the runtime's (`Wr`).
- `RegK`: a cut's region is the frame, bytes the function only reads or writes outside the heap, or a block's;
  a call into the runtime misses it (`eff_rt`).
- `fresh_heap`: new regions in blocks.
-/

namespace ProverAsm.Whir.X64.HeapFn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Commit.X64.Finish (OutF MineF callee_out callee_stack scratch_ret frame_stack)

@[expose] public section

/-- The outer memory: the runtime's at the entry and the stack below the frame. -/
abbrev OutH (σ0 : RtState) (S fsz : Nat) (m0 : MachineData) : BitVec 64 → Prop := OutF σ0 S fsz m0 fun _ => False

/-- A byte the function only reads. -/
abbrev Mine (σ0 : RtState) (S : Nat) (m0 : MachineData) : BitVec 64 → Prop := MineF σ0 S m0 fun _ => False

/-- A heap byte: the runtime's at the entry or not data memory then. -/
def Hb (σ0 : RtState) (m0 : MachineData) (a : BitVec 64) : Prop := σ0.own a ∨ Unm m0 a

/-- A byte in use at the entry: data memory, not the runtime's. -/
def Nb (σ0 : RtState) (m0 : MachineData) (a : BitVec 64) : Prop := (m0.dmem.get? a).isSome ∧ ¬σ0.own a

/-- A cut's state in the function: writes to heap bytes are the cut's heap part. -/
abbrev AtH [Host] (k : Nat) (m0 : MachineData) (fsz : Nat) (σ0 : RtState) (S : Nat) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 fsz (OutH σ0 S fsz m0) (fun _ => Hb σ0 m0) c P g st (rtRel σ0.own)

/-- A byte the function may write: none of the runtime's, none of its GOT slots'. -/
def Wr [Kraken.Labels] (σ : RtState) (a : BitVec 64) : Prop :=
  ¬σ.own a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i

/-- **The machine along the function**: the direction flag clear, the runtime at `σ`, the hole left alone. -/
structure Run [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : MachineData) :
    Prop where
  df : d.df = false
  rt : RtAt rt σ0 m0 σ d
  hole : HoleKept m0 d

/-- A region: the frame, bytes in use at the entry and off the stack, or a block's bytes. -/
def RegK (σ0 : RtState) (S : Nat) (m0 : MachineData) (fsz : Nat) (σ : RtState) (b : BitVec 64) (n : Nat) : Prop :=
  (b = rspOf m0 - BitVec.ofNat 64 fsz ∧ n = fsz + 8) ∨ (∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i)) ∨
    ∀ i < n, Hb σ0 m0 (b + BitVec.ofNat 64 i) ∧ ¬σ.own (b + BitVec.ofNat 64 i)

end

public section

/-! ## Bytes -/

section
variable {σ0 : RtState} {m0 : MachineData} {a : BitVec 64}

theorem Hb.not_nb (h : Hb σ0 m0 a) (h' : Nb σ0 m0 a) : False :=
  h.elim h'.2 fun hu => by
    have := h'.1
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

theorem Mine.nb {S : Nat} (h : Mine σ0 S m0 a) : Nb σ0 m0 a := ⟨h.1, h.2.1⟩

/-- Two ranges with no common byte are apart. -/
theorem apart_of_bytes {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ i < n, ∀ j < k, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) : Apart a n b k := by
  unfold Apart
  unfold NoWrap at ha hb
  rcases Nat.lt_or_ge a.toNat b.toNat with hlt | hge
  · by_contra hc
    refine h (b.toNat - a.toNat) (by omega) 0 hk (BitVec.eq_of_toNat_eq ?_)
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · by_contra hc
    refine h 0 hn (a.toNat - b.toNat) (by omega) (BitVec.eq_of_toNat_eq ?_)
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega

theorem inLim_nil {env : Env} : ¬InLim env [] a := fun ⟨_, hq, _⟩ => by cases hq

theorem inLim_cons {env : Env} {q : Nat × Nat × Nat} {l : List (Nat × Nat × Nat)} :
    InLim env (q :: l) a ↔ (∃ b sz, env.regions[q.1]? = some (b, sz) ∧ b.toNat + q.2.1 ≤ a.toNat ∧
      a.toNat < b.toNat + q.2.2) ∨ InLim env l a := by
  simp only [InLim, List.exists_mem_cons_iff]

/-- A byte of the ranges `(r, lo, hi) :: l`, given region `r`. -/
theorem inLim_cases {env : Env} {r lo hi : Nat} {l : List (Nat × Nat × Nat)} {b : BitVec 64} {n : Nat}
    (hr : env.regions[r]? = some (b, n)) (h : InLim env ((r, lo, hi) :: l) a) :
    (b.toNat + lo ≤ a.toNat ∧ a.toNat < b.toNat + hi) ∨ InLim env l a := by
  rcases inLim_cons.mp h with ⟨b', n', hb, h1, h2⟩ | h
  · have := hr.symm.trans hb
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact .inl ⟨h1, h2⟩
  · exact .inr h

end

section
variable [Kraken.Labels] {rt : Runtime} {S fsz : Nat} {σ0 σ : RtState} {m0 : MachineData} {a : BitVec 64}

/-- A stack byte is in use at the entry. -/
theorem stack_nb (hrt : RtPre rt S σ0 m0) (h : scratchRet m0 S a) : Nb σ0 m0 a :=
  ProverAsm.Commit.X64.Finish.stack_ok hrt h

/-- A byte in use at the entry is not the runtime's later. -/
theorem Nb.not_own {d : MachineData} (h : Nb σ0 m0 a) (hr : RtAt rt σ0 m0 σ d) : ¬σ.own a :=
  fun ho => Hb.not_nb (hr.2.2 a ho) h

/-- A GOT slot's byte is in use at the entry. -/
theorem got_nb (hrt : RtPre rt S σ0 m0) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    Nb σ0 m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hw, -, hno⟩ := hrt.2.2.2.2.1.1 l hl
  exact ⟨by rw [WordAt.get? hw hi]; rfl, hno i hi⟩

/-- The function may write its stack. -/
theorem Wr.stack (hrt : RtPre rt S σ0 m0) {d : MachineData} (hr : RtAt rt σ0 m0 σ d) (h : scratchRet m0 S a) : Wr σ a :=
  ⟨(stack_nb hrt h).not_own hr, fun l hl i hi he => hrt.2.2.2.2.2 l hl i hi (he ▸ h)⟩

/-- The function may write its blocks. -/
theorem Wr.heap (hrt : RtPre rt S σ0 m0) (h : Hb σ0 m0 a) (ho : ¬σ.own a) : Wr σ a :=
  ⟨ho, fun _ hl _ hi he => Hb.not_nb h (he ▸ got_nb hrt hl hi)⟩

/-- A region of `Regions`, mapped at the entry, is the function's to read and to write. -/
theorem region_mine (hrt : RtPre rt S σ0 m0) {rs : List (BitVec 64 × Nat)} (hr : Regions σ0 m0 S rs)
    {r : BitVec 64 × Nat} (hmem : r ∈ rs) (hmap : Mapped m0.dmem r.1 r.2) {i : Nat} (hi : i < r.2) :
    Mine σ0 S m0 (r.1 + BitVec.ofNat 64 i) :=
  ProverAsm.Commit.X64.Finish.mineF_of_region hrt hmap (hr.1 r hmem).1 (hr.1 r hmem).2.1 (fun _ _ h => h) hi

theorem Wr.region {rs : List (BitVec 64 × Nat)} (hr : Regions σ0 m0 S rs) {d : MachineData}
    (hrt : RtAt rt σ0 m0 σ d) {r : BitVec 64 × Nat} (hmem : r ∈ rs) (hmap : Mapped m0.dmem r.1 r.2) {i : Nat}
    (hi : i < r.2) : Wr σ (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, hno, hg⟩ := hr.1 r hmem
  refine ⟨Nb.not_own ⟨hmap i hi, hno i hi⟩ hrt, fun l hl j hj he => hg l hl j hj ?_⟩
  rw [← he]
  unfold InRange
  rw [show r.1 + BitVec.ofNat 64 i - r.1 = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-! ## Blocks -/

/-- A block that `malloc` handed out. -/
theorem newBlk_of {d1 d2 : MachineData} {σ1 σ2 : RtState} {Sr n : Nat} {p : BitVec 64}
    (hrt : RtAt rt σ0 m0 σ1 d1) (hk : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    (hH : Handed Sr σ1 σ2 (fun _ ↦ False) d1 d2 p n) : NewBlk σ0 m0 σ2 d2 p n := by
  refine ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩
  rcases (hH.2.2 i hi).1 with h | h | h
  · exact hrt.2.2 _ h
  · exact hk.isNoneRt h
  · exact h.elim

end

/-! ## Ghosts -/

/-- A ghost below `K`, where `σ` sets none, is kept. -/
theorem sv_low {σ : List (Nat × Sym)} {K : Nat} (h : σ.all (fun q => decide (K ≤ q.1)) = true) {j : Nat}
    (hj : j < K) : sv σ j = .var j := by
  unfold sv
  cases hl : σ.lookup j with
  | none => rfl
  | some v =>
    have := List.all_eq_true.mp h _ (mem_of_lookup hl)
    simp only [decide_eq_true_eq] at this
    omega

theorem gOf_low [Kraken.Labels] {σ : List (Nat × Sym)} {K : Nat}
    (h : σ.all (fun q => decide (K ≤ q.1)) = true) {j : Nat} (hj : j < K) (env : Env) :
    gOf σ env j = env.vars j := by
  unfold gOf
  rw [sv_low h hj]
  rfl

theorem gC_low [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {K : Nat}
    (h : σ.all (fun q => decide (K ≤ q.1)) = true) (hr : res.all (fun q => decide (K ≤ q.2)) = true) {j : Nat}
    (hj : j < K) (env : Env) (d : MachineData) : gC σ res [] env d j = env.vars j := by
  unfold gC
  have : res.find? (fun q => q.2 == j) = none := List.find?_eq_none.mpr fun q hq => by
    have := List.all_eq_true.mp hr q hq
    simp only [decide_eq_true_eq] at this
    simp only [beq_iff_eq]
    omega
  rw [this, sv_low h hj]
  rfl

/-! ## The cuts -/

section
variable [Host] {k : Nat} {rt : Runtime} {S fsz : Nat} {σ0 σ : RtState} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}

/-- The frame's base. -/
theorem base17 (hA : AtH k m0 fsz σ0 S c P g st) : g 17 = rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [← hA.fixed.base]; bv_omega

/-- The frame's region. -/
theorem frame_region (hA : AtH k m0 fsz σ0 S c P g st) (hrs : c.rs[0]? = some (17, fsz + 8)) (d : MachineData) :
    (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8) := by
  show (c.regions g)[0]? = _
  rw [Cut.regions_get, hrs, ← base17 hA]; rfl

/-- **A byte of a frame range** is on the stack. -/
theorem frame_byte (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {lo hi : Nat} (hhi : hi ≤ fsz + 8) {a : BitVec 64}
    (h : (rspOf m0 - BitVec.ofNat 64 fsz).toNat + lo ≤ a.toNat ∧
      a.toNat < (rspOf m0 - BitVec.ofNat 64 fsz).toNat + hi) : scratchRet m0 S a := by
  have := hrt.1.1
  rw [toNat_sub_ofNat (by omega)] at h
  exact frame_stack hrt hS (by omega) (by omega)

/-- **The machine across a leaf** that writes only what the function may. -/
theorem Run.leaf (h : Run rt σ0 m0 σ st.data) (hA : AtH k m0 fsz σ0 S c P g st)
    (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hW : ∀ a, InLim (c.envAt k g st.data) lim a → Wr σ a) : Run rt σ0 m0 σ st'.data where
  df := hm.df.trans h.df
  rt := h.rt.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) (fun a ha => (hW a ha).1)
    fun l hl i hi ha => (hW _ ha).2 l hl i hi rfl
  hole := h.hole.trans fun p _ hn => by
    rw [hm.outside p fun r b sz hb hc ↦ ?_]
    · exact hn
    have := hA.wf.mapped r b sz hb (p.toNat - b.toNat) (by omega)
    rw [← Env.addr_in_ro hA.wf hb hc.1] at this
    change (st.data.dmem.get? p).isSome at this
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this

/-- Bytes a leaf does not write. -/
theorem leaf_byte (hA : AtH k m0 fsz σ0 S c P g st) (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) {a : BitVec 64}
    (h : ¬InLim (c.envAt k g st.data) lim a) : st'.data.dmem.get? a = st.data.dmem.get? a :=
  hm.sameOutside_within hA.wf hw a h

/-- **A byte in use at the entry and off the stack** is as at the entry, at a cut whose dirty ranges are the frame's. -/
theorem mine_kept (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) (hA : AtH k m0 fsz σ0 S c P g st)
    (hrs : c.rs[0]? = some (17, fsz + 8)) (hd : c.dirty = [(0, 0, fsz)]) {a : BitVec 64} (ha : Mine σ0 S m0 a) :
    st.data.dmem.get? a = m0.dmem.get? a := by
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · rw [hd] at h
    rcases inLim_cases (frame_region hA hrs _) h with h | h
    · exact ha.2.2.1 (frame_byte hrt hS (by omega) h)
    · exact inLim_nil h
  · exact Hb.not_nb h ha.nb
  · exact ha.not_out hrt h
  · exact ha.not_unm h

/-- **An edge's coverage**: the frame's dirty range carries over, a byte written elsewhere is a heap byte. -/
theorem cov_heap {B : Cut2} {g' : Nat → BitVec 64} {d d' : MachineData} (hrsA : c.rs[0]? = some (17, fsz + 8))
    (hrsB : B.rs[0]? = some (17, fsz + 8)) (hg : g' 17 = g 17) (hdB : B.dirty = [(0, 0, fsz)])
    {lim : List (Nat × Nat × Nat)} (hd : c.dirty = [(0, 0, fsz)])
    (hl : ∀ a, InLim (c.envAt k g d) lim a → InLim (c.envAt k g d) [(0, 0, fsz)] a ∨ Hb σ0 m0 a) :
    ∀ a, InLim (c.envAt k g d) (c.dirty ++ lim) a ∨ Hb σ0 m0 a →
      InLim (B.envAt k g' d') B.dirty a ∨ Hb σ0 m0 a := by
  have hA0 : (c.envAt k g d).regions[0]? = some (g 17, fsz + 8) := by
    show (c.regions g)[0]? = _; rw [Cut.regions_get, hrsA]; rfl
  have hB0 : (B.envAt k g' d').regions[0]? = some (g 17, fsz + 8) := by
    show (B.regions g')[0]? = _; rw [Cut.regions_get, hrsB, ← hg]; rfl
  have key : ∀ a, InLim (c.envAt k g d) [(0, 0, fsz)] a → InLim (B.envAt k g' d') B.dirty a := fun a h => by
    rcases inLim_cases hA0 h with h | h
    · rw [hdB]; exact inLim_cons.mpr (.inl ⟨_, _, hB0, h.1, h.2⟩)
    · exact (inLim_nil h).elim
  rintro a (h | h)
  · rcases inLim_append.mp h with h | h
    · rw [hd] at h; exact .inl (key a h)
    · exact (hl a h).imp_left (key a)
  · exact .inr h

/-! ## New regions -/

/-- **New regions in blocks**: `B`'s regions from `n0` on lie in heap bytes, mapped and pairwise apart, and its others
are bytes in use at the entry. -/
theorem fresh_heap {B : Cut2} {g' : Nat → BitVec 64} {n0 : Nat} {d : MachineData}
    (hstd : ∀ r < n0, ∀ b n, (B.regions g')[r]? = some (b, n) →
      0 < n ∧ NoWrap b n ∧ ∀ i < n, Nb σ0 m0 (b + BitVec.ofNat 64 i))
    (hnew : ∀ r, n0 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) →
      0 < n ∧ NoWrap b n ∧ Mapped d.dmem b n ∧ ∀ i < n, Hb σ0 m0 (b + BitVec.ofNat 64 i))
    (hpair : ∀ r r2 b n b2 n2, n0 ≤ r → n0 ≤ r2 → r ≠ r2 → (B.regions g')[r]? = some (b, n) →
      (B.regions g')[r2]? = some (b2, n2) → Apart b n b2 n2)
    (hborn : ∀ r, n0 ≤ r → r < B.rs.length → r ∈ B.born) : Fresh2 m0 d (OutH σ0 S fsz m0) B g' n0 := by
  intro r hr b n hb
  obtain ⟨h0, hnw, hmap, hh⟩ := hnew r hr b n hb
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 _ => ?_, fun hnb => absurd (hborn r hr ?_) hnb, fun _ i hi => ?_⟩
  · rcases Nat.lt_or_ge r2 n0 with h2 | h2
    · obtain ⟨h02, hnw2, hn2⟩ := hstd r2 h2 b2 n2 hb2
      exact apart_of_bytes hnw hnw2 h0 h02 fun i hi j hj he => Hb.not_nb (hh i hi) (he ▸ hn2 j hj)
    · exact hpair r r2 b n b2 n2 hr h2 (Ne.symm hne) hb hb2
  · rw [Cut.regions_get] at hb
    rcases Nat.lt_or_ge r B.rs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hb; cases hb
  · exact (hh i hi).imp .inl fun h => Option.isNone_iff_eq_none.mp h

/-! ## Calls into the runtime -/

/-- **A callee's runtime precondition**, entered at the frame's base with `Sr` bytes. -/
theorem call_pre (hrt0 : RtPre rt S σ0 m0) {Sr : Nat} (hSr : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hr : RtAt rt σ0 m0 σ d) : RtPre rt Sr σ d :=
  ProverAsm.Commit.X64.Finish.callee_rtPre_rt (X := fun _ => False) hrt0 (fun _ h => h.elim) hSr hd
    (show ∀ p, ¬(σ0.own p ∨ False) → _ from fun _ hp h => hk.getRt (fun ho => hp (.inl ho)) h)
    ⟨hr.1, hr.2.1.1, hr.got, fun a ha => (hr.2.2 a ha).imp_right .inl⟩

/-- A callee's scratch stack: outer memory, on the function's stack, below the frame. -/
theorem call_scratch (hrt0 : RtPre rt S σ0 m0) {Sr : Nat} (hSr : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (ha : scratch d Sr a) :
    OutH σ0 S fsz m0 a ∧ a.toNat < (rspOf m0).toNat - fsz ∧ scratchRet m0 S a :=
  ⟨(callee_out hrt0 hSr hd ha).1, (callee_out (X := fun _ => False) hrt0 hSr hd ha).2,
    (callee_stack hrt0 hSr hd (scratch_ret ha)).1⟩

/-- **A region is none of a callee's memory**: not the runtime's, not the callee's stack. -/
theorem RegK.call (hrt0 : RtPre rt S σ0 m0) {Sr : Nat} (hSr : Sr + fsz ≤ S) {d d1 : MachineData}
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) (hr : RtAt rt σ0 m0 σ d) {b : BitVec 64} {n : Nat}
    (h : RegK σ0 S m0 fsz σ b n) {i : Nat} (hi : i < n) :
    ¬σ.own (b + BitVec.ofNat 64 i) ∧ ¬scratch d1 Sr (b + BitVec.ofNat 64 i) := by
  have hS1 := hrt0.1.1
  have hS2 := hrt0.1.2.1
  rcases h with ⟨rfl, rfl⟩ | h | h
  · have hlo := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
    have he : (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - fsz + i := by
      rw [toNat_add_ofNat _ _ (by omega), hlo]
    refine ⟨(stack_nb hrt0 (frame_stack (fsz := fsz) hrt0 (by omega) (by omega) (by omega))).not_own hr,
      fun hs => ?_⟩
    have := (call_scratch hrt0 hSr hd hs).2.1
    omega
  · exact ⟨(h i hi).nb.not_own hr, fun hs => (h i hi).2.2.1 (call_scratch hrt0 hSr hd hs).2.2⟩
  · exact ⟨(h i hi).2, fun hs => Hb.not_nb (h i hi).1 (stack_nb hrt0 (call_scratch hrt0 hSr hd hs).2.2)⟩

/-- **A call into the runtime that is given nothing**, as the call rule asks it. -/
theorem eff_rt (hrt0 : RtPre rt S σ0 m0) {Sr : Nat} (hSr : Sr + fsz ≤ S) {d1 d2 : MachineData} {σ' : RtState}
    (hpost : RtPost rt Sr σ σ' (fun _ => False) d1 d2) (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz)
    (hk : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hr : RtAt rt σ0 m0 σ d1) {E : Env} {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat}
    (hmap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → Mapped d1.dmem b n)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → RegK σ0 S m0 fsz σ b n) :
    CallEff E (OutH σ0 S fsz m0) m0 B g' p []
      (fun a => σ.own a ∨ scratch d1 Sr a ∨ False ∨ (d1.dmem.get? a).isNone) d1 d2 (rtRel σ0.own) :=
  CallEff.of_rt hpost hk hr.2.2 (fun _ h => .inl (.inl h)) (fun _ h => .inl (call_scratch hrt0 hSr hd h).1)
    (fun _ h => h.elim) hmap fun r b n hb _ hi h => by
      obtain ⟨h1, h2⟩ := (hreg r b n hb).call hrt0 hSr hd hr hi
      exact h.elim h1 fun h => h.elim h2 id

/-- The machine after a call into the runtime. -/
theorem Run.rt_call {Sr : Nat} {d1 d2 : MachineData} {σ' : RtState} (h : Run rt σ0 m0 σ d1)
    (hk : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hpost : RtPost rt Sr σ σ' (fun _ => False) d1 d2)
    (hdf : d2.df = false) (hh : HoleKept d1 d2) : Run rt σ0 m0 σ' d2 where
  df := hdf
  rt := ⟨hpost.inv, ⟨hpost.apart, h.rt.call hpost⟩, fun a ha => by
    rcases hpost.owns a ha with h' | h' | h'
    · exact h.rt.2.2 a h'
    · exact hk.isNoneRt h'
    · exact h'.elim⟩
  hole := h.hole.trans hh

/-- A block's byte across a call into the runtime. -/
theorem blk_rt (hrt0 : RtPre rt S σ0 m0) {Sr : Nat} (hSr : Sr + fsz ≤ S) {d1 d2 : MachineData} {σ' : RtState}
    (hpost : RtPost rt Sr σ σ' (fun _ => False) d1 d2) (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz)
    {a : BitVec 64} (hh : Hb σ0 m0 a) (ho : ¬σ.own a) (hm : (d1.dmem.get? a).isSome) :
    d2.dmem.get? a = d1.dmem.get? a := by
  refine hpost.frame a fun h => ?_
  rcases h with h | h | h | h
  · exact ho h
  · exact Hb.not_nb hh (stack_nb hrt0 (call_scratch hrt0 hSr hd h).2.2)
  · exact h
  · rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- **`malloc` of `n` bytes**, called from a leaf at the frame's base, up to a cut `B` with no new region: the machine
after it, and either no block (RAX `0`) or a new live block of `n` bytes at RAX. -/
theorem call_malloc (hrt0 : RtPre rt S σ0 m0) {Sr : Nat} (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr)
    (hA : AtH k m0 fsz σ0 S c P g st) {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (c.envAt k g st.data) k st1 (.call "malloc" i)) (hrun : Run rt σ0 m0 σ st1.data)
    (hsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz) {n : Nat} (hn : (reg st1.data .rdi).toNat = n)
    (hn0 : 0 < n)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g st.data).regions[r]? = some (b, n) →
      RegK σ0 S m0 fsz σ b n)
    {B : Cut2} (hi : B.i = i) {σg : List (Nat × Sym)} {res : List (Reg64 × Nat)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 σg res [] c B p Sy lim [] [] = true) (hlen : B.rs.length ≤ p)
    (hal : B.aliases = [])
    (hbd : ∀ d : MachineData, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σg res [] (c.envAt k g st.data) d) d)).toNat < q.2)
    (hcov : ∀ d : MachineData, ∀ a, InLim (c.envAt k g st.data) (c.dirty ++ lim) a ∨ Hb σ0 m0 a →
      InLim (B.envAt k (gC σg res [] (c.envAt k g st.data) d) d) B.dirty a ∨ Hb σ0 m0 a)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : ∀ (d : MachineData) (σ' : RtState), Run rt σ0 m0 σ' d → RtPost rt Sr σ σ' (fun _ ↦ False) st1.data d →
      ((reg d .rax = 0 ∧ σ'.live = σ.live) ∨ (reg d .rax ≠ 0 ∧ NewBlk σ0 m0 σ' d (reg d .rax) n ∧
        MallocAligned n (reg d .rax) ∧ σ'.live = (reg d .rax, n) :: σ.live)) →
      P' (gC σg res [] (c.envAt k g st.data) d) d) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtH k m0 fsz σ0 S B P' g' st') st1 := by
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  refine Eventually.mono (At2.call hA hm hpc (hmal σ) ⟨call_pre hrt0 hSr hsp hk hrun.rt, by omega, hrun.df⟩ hi
    (σ := σg) (res := res) (resM := []) (p := p) (lim := lim) (clim := []) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone) hok ?_)
    fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ1, hpost, hcase, hhole⟩, hdf2⟩
  refine ⟨eff_rt hrt0 hSr hpost hsp hk hrun.rt (fun r b n hb i hi => hk1 _ (hA.wf.mapped r b n hb i hi)) hreg,
    (fun c hc => by cases hc), fresh2_none hlen, (fun q hq => by rw [hal] at hq; cases hq), hbd st2.data,
    fun a h => (hcov st2.data a (by rwa [List.append_nil] at h)).imp_right .inl, ?_⟩
  refine hP st2.data σ1 (hrun.rt_call hk hpost hdf2 hhole) hpost ?_
  rcases hcase with h | ⟨h0, hH, ha, hl⟩
  · exact .inl h
  · rw [hn] at hH ha hl
    exact .inr ⟨h0, newBlk_of hrun.rt hk hH, ha, hl⟩

/-! ## `memset` -/

/-- **`memset` in a block**, as the call rule asks it: `n` bytes at `b`, none of a region's. -/
theorem eff_memset (hrt0 : RtPre rt S σ0 m0) {Sr : Nat} (hSr : Sr + fsz ≤ S) {d1 d2 : MachineData}
    (hpost : UpToScratch Sr MemsetPost d1 d2) (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz)
    (hr : RtAt rt σ0 m0 σ d1) (hb : ∀ a, InRange (reg d1 .rdi) (reg d1 .rdx).toNat a → Hb σ0 m0 a)
    {E : Env} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat}
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → RegK σ0 S m0 fsz σ b n ∧
      ∀ i < n, Nb σ0 m0 (b + BitVec.ofNat 64 i)) :
    CallEff E (OutH σ0 S fsz m0) m0 B g' p []
      (fun a => InRange (reg d1 .rdi) (reg d1 .rdx).toNat a ∨ scratch d1 Sr a) d1 d2 (rtRel σ0.own) := by
  obtain ⟨⟨dm, ⟨-, -, hso, hsv⟩, hsc⟩, hk⟩ := hpost
  refine ⟨fun a ha => ?_, fun a h => ?_, fun r b n hb' i hi h => ?_, Kept.toRel hk, hsv.1⟩
  · rw [hsc a fun h => ha (.inr (.inl (.inr h)))]
    exact hso a fun h => ha (.inr (.inl (.inl h)))
  · exact h.elim (fun h => (hb a h).imp_left .inl) fun h => .inl (call_scratch hrt0 hSr hd h).1
  · obtain ⟨h1, h2⟩ := hreg r b n hb'
    exact h.elim (fun h => Hb.not_nb (hb _ h) (h2 i hi)) (h1.call hrt0 hSr hd hr hi).2

/-- The machine after `memset` in a block. -/
theorem Run.memset (hrt0 : RtPre rt S σ0 m0) {Sr : Nat} (hSr : Sr + fsz ≤ S) {d1 d2 : MachineData}
    (h : Run rt σ0 m0 σ d1) (hpost : UpToScratch Sr MemsetPost d1 d2) (hdf : d2.df = false)
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) (hk1 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    (hmap : Mapped d1.dmem (reg d1 .rdi) (reg d1 .rdx).toNat)
    (hb : ∀ a, InRange (reg d1 .rdi) (reg d1 .rdx).toNat a → Hb σ0 m0 a ∧ ¬σ.own a) :
    Run rt σ0 m0 σ d2 := by
  obtain ⟨⟨dm, ⟨-, -, hso, -⟩, hsc⟩, hk⟩ := hpost
  have hfr : SameOutside d1.dmem d2.dmem (fun a => InRange (reg d1 .rdi) (reg d1 .rdx).toNat a ∨ scratch d1 Sr a) :=
    fun a ha => (hsc a fun h => ha (.inr h)).trans (hso a fun h => ha (.inl h))
  have hW : ∀ a, InRange (reg d1 .rdi) (reg d1 .rdx).toNat a ∨ scratch d1 Sr a → Wr σ a := fun a ha =>
    ha.elim (fun ha => .heap hrt0 (hb a ha).1 (hb a ha).2) fun ha => .stack hrt0 h.rt (call_scratch hrt0 hSr hd ha).2.2
  refine ⟨hdf, h.rt.frame hfr hk (fun a ha => (hW a ha).1) fun l hl i hi ha => (hW _ ha).2 l hl i hi rfl,
    h.hole.trans (.of_sameOutside hfr fun a ha => ?_)⟩
  rcases ha with ha | ha
  · exact hmap.isSome_of_inRange ha
  · exact (call_pre hrt0 hSr hd hk1 h.rt).1.isSome_of_scratch (Nat.le_refl _) ha

/-- The bytes `memset` leaves. -/
theorem memset_bytes {Sr : Nat} {d1 d2 : MachineData} (hpost : UpToScratch Sr MemsetPost d1 d2)
    (hrt0 : RtPre rt S σ0 m0) (hSr : Sr + fsz ≤ S) (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz)
    {i : Nat} (hi : i < (reg d1 .rdx).toNat) (hb : Hb σ0 m0 (reg d1 .rdi + BitVec.ofNat 64 i)) :
    d2.dmem.get? (reg d1 .rdi + BitVec.ofNat 64 i) = some (UInt8.ofNat (reg d1 .rsi).toNat) := by
  obtain ⟨⟨dm, ⟨-, hby, -, -⟩, hsc⟩, -⟩ := hpost
  rw [hsc _ fun h => Hb.not_nb hb (stack_nb hrt0 (call_scratch hrt0 hSr hd h).2.2)]
  have := hby i (by simpa using hi)
  simpa using this

end

end

end ProverAsm.Whir.X64.HeapFn
