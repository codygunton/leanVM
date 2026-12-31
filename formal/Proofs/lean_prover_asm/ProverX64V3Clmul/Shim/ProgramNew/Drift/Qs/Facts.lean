module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.WalksS
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Kit.Call
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Contract
public import ProverAsm.Commit.X64.Arith
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `quicksort`: from cut to cut

`quicksort` is a sort of the slice with a scratch (`Kit`), its frame the 144 bytes below the return address;
it reads the ancestor pivot too, if any (`pre_base`).

- `SsQ`, the facts at the small sort's cut `ss`: the slice holds `A ++ cur ++ B`, a permutation of `xs`, `cur` at
  most 32 entries. `XQ`, those at the return's cut `x`: the slice holds a permutation of `xs`. `Done`, the return;
  `x_run` reaches it from `x`.
- `Win`: a window of the slice or the scratch. `leafW`: a leaf into a cut whose regions are the frame, the GOT slot
  and windows pairwise apart. `Same`, `leaf_same`: the bytes a leaf from such a cut keeps.
- `ent_put`: a leaf's four words are an entry; `lds_eval`, `ites_eval`: the words of a region's entry.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure04
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open ProverAsm.Commit.X64 (ult_toNat)
open Kit (Base Hv RegsOk BornApart RegionOk)

set_option Elab.async false

@[expose] public section

/-- The function's outer memory. -/
abbrev Out (σ : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop := Kit.Out F σ S m0 a

/-- A cut whose frame is its first region, 152 bytes, its dirty range the 144 below the return address. -/
abbrev FrameCut (c : Cut2) : Prop := Kit.FrameCut F c

/-- A cut's facts. -/
abbrev Pq [Kraken.Labels] (rt : Runtime) (σ : RtState) (S : Nat) (m0 : MachineData) (B : Cut2)
    (Q : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Kit.Pq F rt σ S m0 B Q g d

/-! ## The function's cuts -/

/-- **The facts at `ss`**, the small sort: the slice holds `A ++ cur ++ B`, a permutation of `xs`; `cur` starts at
ghost 20, its length ghost 21, at most 32. -/
def SsQ (xs : List Ent) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ A cur B : List Ent, (A ++ cur ++ B).Perm xs ∧ ElemsAt EntAt 32 d.dmem (reg m0 .rdi) (A ++ cur ++ B) ∧
    g 20 = reg m0 .rdi + BitVec.ofNat 64 (32 * A.length) ∧ (g 21).toNat = cur.length ∧ cur.length ≤ 32

/-- **The facts at `x`**, the return: the slice holds a permutation of `xs`. -/
def XQ (xs : List Ent) (m0 : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ys : List Ent, ys.Perm xs ∧ ElemsAt EntAt 32 d.dmem (reg m0 .rdi) ys

/-- **Where a run of `quicksort` ends**: its return, `SortBcPost`. -/
def Done [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List Ent) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ SortBcPost rt S σ xs m0 st.data

/-- **`quicksort`'s precondition as a sort with a scratch**, reading the ancestor pivot, if any. -/
theorem pre_base [Kraken.Labels] {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List Ent} {m0 : MachineData}
    (hpre : QsPre rt S σ L xs m0) : ∃ rm, Base rt S σ xs rm m0 ∧
      (reg m0 .r9 = 0 ∧ rm = [] ∨ reg m0 .r9 ≠ 0 ∧ rm = [(reg m0 .r9, 32)]) := by
  obtain ⟨hrt, hdf, hv, hn, -, hms, -, -, ha, hend⟩ := hpre
  rcases ha with ⟨h0, hreg⟩ | ⟨h0, hma, hreg⟩
  · exact ⟨[], ⟨hrt, hv, hn, hms, fun x hx => absurd hx List.not_mem_nil, hreg, (by call_rule.df hdf), hend⟩, .inl ⟨h0, rfl⟩⟩
  · exact ⟨[(reg m0 .r9, 32)], ⟨hrt, hv, hn, hms, fun x hx => by rw [List.mem_singleton.mp hx]; exact hma, hreg,
      (by call_rule hdf), hend⟩, .inr ⟨h0, rfl⟩⟩

theorem frameCut_ss : FrameCut ss := ⟨rfl, fun _ hq => List.mem_singleton.mp hq⟩
theorem frameCut_x : FrameCut x := ⟨rfl, fun _ hq => List.mem_singleton.mp hq⟩

/-! ## Arithmetic -/

/-- A constant added to an address. -/
theorem add_c {v y : BitVec 64} {a b c : Nat} (hy : y = v + BitVec.ofNat 64 a) (h : a + c = b) :
    BitVec.ofNat 64 c + y = v + BitVec.ofNat 64 b := by
  rw [hy, ← h, BitVec.add_comm, addr_add]

/-- An address by an equal offset. -/
theorem off_eq {v y : BitVec 64} {a b : Nat} (hy : y = v + BitVec.ofNat 64 a) (h : a = b) :
    y = v + BitVec.ofNat 64 b := by
  rw [hy, h]

/-- A constant added to an address, on the right. -/
theorem add_c' {v y : BitVec 64} {a b c : Nat} (hy : y = v + BitVec.ofNat 64 a) (h : a + c = b) :
    y + BitVec.ofNat 64 c = v + BitVec.ofNat 64 b := by
  rw [hy, ← h, addr_add]

/-- `-32`, as the code has it. -/
theorem m32_eq : BitVec.ofNat 64 18446744073709551584 = -BitVec.ofNat 64 32 := by decide

theorem m32_add {b : BitVec 64} {a c : Nat} (h : a + 32 = c) :
    (b + BitVec.ofNat 64 c) + BitVec.ofNat 64 18446744073709551584 = b + BitVec.ofNat 64 a := by
  rw [← h, ← addr_add b a 32, m32_eq, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

theorem ofNat_toNat' {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- `32 i`, by the code's shift. -/
theorem shl5_ofNat {i : Nat} (h : i ≤ 2 ^ 20) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [ProverAsm.Commit.X64.shl5_toNat (by rw [ofNat_toNat' (by omega)]; omega), ofNat_toNat' (by omega),
    ofNat_toNat' (by omega)]

theorem of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `i < j`, on words. -/
theorem ult_ofNat {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 j) = decide (i < j) := by
  rw [ult_toNat, ofNat_toNat' hi, ofNat_toNat' hj]

/-- `i = j`, on words. -/
theorem eq_ofNat {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 j) = decide (i = j) := by
  rw [ProverAsm.Commit.X64.eq_toNat, ofNat_toNat' hi, ofNat_toNat' hj]

/-- An index counted up. -/
theorem inc_ofNat (i : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

/-- A difference of counts. -/
theorem sub_ofNat {i j : Nat} (h : j ≤ i) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 j) = BitVec.ofNat 64 (i - j) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  conv_lhs => rw [show i = (i - j) + j by omega]
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

section
variable [Kraken.Labels] {E : Env}

theorem ev_add64 (a b : Sym) : (add64 a b).eval E = a.eval E + b.eval E := ev_add a b

/-- A ghost an edge leaves out. -/
theorem gOf_out {σ : List (Nat × Sym)} (h : σ.all (fun q => decide (42 ≤ q.1 ∧ q.1 ≤ 48)) = true) {j : Nat}
    (hj : j < 42 ∨ 48 < j) : gOf σ E j = E.vars j := by
  have hl : σ.lookup j = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    have := of_decide_eq_true (List.all_eq_true.mp h p hp)
    exact bne_iff_ne.mpr (by omega)
  show (sv σ j).eval E = _
  unfold sv
  rw [hl]
  rfl

end

/-! ## Windows -/

/-- A window of the scratch (`scr`) or of the slice: `n` bytes from its byte `o`. -/
structure Win where
  scr : Bool
  o : Nat
  n : Nat

/-- The window's address. -/
def Win.addr (m0 : MachineData) (w : Win) : BitVec 64 :=
  (if w.scr then reg m0 .rdx else reg m0 .rdi) + BitVec.ofNat 64 w.o

/-- The window is not empty and lies in the scratch or the slice. -/
def Win.Ok (m0 : MachineData) (xs : List Ent) (w : Win) : Prop :=
  0 < w.n ∧ w.o + w.n ≤ 32 * (if w.scr then (reg m0 .rcx).toNat else xs.length)

/-- Two windows apart. -/
def Win.Dis (w w' : Win) : Prop := w.scr ≠ w'.scr ∨ w.o + w.n ≤ w'.o ∨ w'.o + w'.n ≤ w.o

/-- A cut's regions with its windows `ws`. -/
def winRs [Kraken.Labels] (m0 : MachineData) (ws : List Win) : List (BitVec 64 × Nat) :=
  (rspOf m0 - BitVec.ofNat 64 F, 152) :: (gotAddr "memcpy", 8) :: ws.map fun w => (w.addr m0, w.n)

/-- **The bytes a leaf keeps**: of the slice, of `n` entries, those outside `[v1, v2)`; of the scratch, of `k`,
those outside `[s1, s2)` and `[s3, s4)`. -/
structure Same (m0 : MachineData) (n k v1 v2 s1 s2 s3 s4 : Nat) (d d' : DataMem) : Prop where
  v : ∀ j < 32 * n, (j < v1 ∨ v2 ≤ j) →
    d'.get? (reg m0 .rdi + BitVec.ofNat 64 j) = d.get? (reg m0 .rdi + BitVec.ofNat 64 j)
  s : ∀ j < 32 * k, (j < s1 ∨ s2 ≤ j) → (j < s3 ∨ s4 ≤ j) →
    d'.get? (reg m0 .rdx + BitVec.ofNat 64 j) = d.get? (reg m0 .rdx + BitVec.ofNat 64 j)

/-- A written range `q` of a cut's region lies in the slice, in its bytes `[v1, v2)`, or in the scratch, in its
bytes `[s1, s2)` or `[s3, s4)`. -/
def LimOk (m0 : MachineData) (n k v1 v2 s1 s2 s3 s4 : Nat) (A : Cut2) (g : Nat → BitVec 64) (q : Nat × Nat × Nat) :
    Prop :=
  (∃ o sz, (A.regions g)[q.1]? = some (reg m0 .rdi + BitVec.ofNat 64 o, sz) ∧ o + q.2.2 ≤ 32 * n ∧
      v1 ≤ o + q.2.1 ∧ o + q.2.2 ≤ v2) ∨
    ∃ o sz, (A.regions g)[q.1]? = some (reg m0 .rdx + BitVec.ofNat 64 o, sz) ∧ o + q.2.2 ≤ 32 * k ∧
      (s1 ≤ o + q.2.1 ∧ o + q.2.2 ≤ s2 ∨ s3 ≤ o + q.2.1 ∧ o + q.2.2 ≤ s4)

/-- A written range of the slice. -/
theorem lim_v {m0 : MachineData} {n k v1 v2 s1 s2 s3 s4 : Nat} {A : Cut2} {g : Nat → BitVec 64} {r o sz lo hi : Nat}
    (h : (A.regions g)[r]? = some (reg m0 .rdi + BitVec.ofNat 64 o, sz)) (h1 : o + hi ≤ 32 * n)
    (h2 : v1 ≤ o + lo ∧ o + hi ≤ v2) : LimOk m0 n k v1 v2 s1 s2 s3 s4 A g (r, lo, hi) := .inl ⟨o, sz, h, h1, h2⟩

/-- A written range of the scratch. -/
theorem lim_s {m0 : MachineData} {n k v1 v2 s1 s2 s3 s4 : Nat} {A : Cut2} {g : Nat → BitVec 64} {r o sz lo hi : Nat}
    (h : (A.regions g)[r]? = some (reg m0 .rdx + BitVec.ofNat 64 o, sz)) (h1 : o + hi ≤ 32 * k)
    (h2 : s1 ≤ o + lo ∧ o + hi ≤ s2 ∨ s3 ≤ o + lo ∧ o + hi ≤ s4) :
    LimOk m0 n k v1 v2 s1 s2 s3 s4 A g (r, lo, hi) := .inr ⟨o, sz, h, h1, h2⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List Ent} {rm : List (BitVec 64 × Nat)}
  {m0 : MachineData} {k : Nat}

/-- The slice and the scratch: neither wraps, apart. -/
theorem spaces (hb : Base rt S σ xs rm m0) : (reg m0 .rdi).toNat + 32 * xs.length < 2 ^ 64 ∧
    (reg m0 .rdx).toNat + 32 * (reg m0 .rcx).toNat ≤ 2 ^ 64 ∧
    ((reg m0 .rdi).toNat + 32 * xs.length ≤ (reg m0 .rdx).toNat ∨
      (reg m0 .rdx).toNat + 32 * (reg m0 .rcx).toNat ≤ (reg m0 .rdi).toNat) :=
  ⟨hb.v_end, hb.s_region.1.1, List.rel_of_pairwise_cons hb.regions.2 (List.mem_cons_self ..)⟩

/-- The GOT slot's ghost at a cut. -/
theorem got18 {C : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) C P g st) (hl : C.labels = labels0) (h1 : C.rs[1]? = some (18, 8)) :
    g 18 = gotAddr "memcpy" := by
  have h : (C.envAt k g st.data).base 1 = (Kraken.Labels.label! "memcpy@GOTPCREL").toBitVec :=
    hA.m.labels "memcpy@GOTPCREL" 1 (by show C.labels.lookup _ = _; rw [hl]; rfl)
  rw [Kit.base_of h1] at h
  exact h

/-- **A cut's windows** are regions of the slice and the scratch, pairwise apart. -/
theorem wins_regs (hb : Base rt S σ xs rm m0) {B : Cut2} {g : Nat → BitVec 64} {ws : List Win} (hro : B.ro = [1])
    (hbn : B.born = (List.range ws.length).map (2 + ·)) (hr : B.regions g = winRs m0 ws)
    (hok : ∀ w ∈ ws, w.Ok m0 xs) (hdis : ws.Pairwise Win.Dis) : RegsOk F σ S m0 B g ∧ BornApart B g := by
  obtain ⟨hv, hs, hap⟩ := spaces hb
  have get : ∀ {r b n}, (winRs m0 ws)[r + 2]? = some (b, n) → ∃ h : r < ws.length, b = ws[r].addr m0 ∧ n = ws[r].n := by
    intro r b n h
    have h' : (ws.map fun w => (w.addr m0, w.n))[r]? = some (b, n) := h
    rw [List.getElem?_map] at h'
    by_cases hr : r < ws.length
    · rw [List.getElem?_eq_getElem hr] at h'
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h')
      exact ⟨hr, h1.symm, h2.symm⟩
    · rw [List.getElem?_eq_none (by omega)] at h'
      cases h'
  refine ⟨fun r b n hbr => ?_, fun r r2 b b2 n n2 hne hbr hbr2 h h2 => ?_⟩
  · rw [hr] at hbr
    match r, hbr with
    | 0, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      refine Kit.frame_regionOk (by rw [hro]; decide) ?_
      intro h
      rw [hbn, List.mem_map] at h
      obtain ⟨i, -, hi⟩ := h
      have hi' : 2 + i = 0 := hi
      omega
    | 1, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      refine Kit.got_ok hb (by rw [hro]; decide) ?_
      intro h
      rw [hbn, List.mem_map] at h
      obtain ⟨i, -, hi⟩ := h
      have hi' : 2 + i = 1 := hi
      omega
    | r + 2, hbr =>
      obtain ⟨hr, rfl, rfl⟩ := get hbr
      have hro' : r + 2 ∉ B.ro := by rw [hro, List.mem_singleton]; omega
      have hbn' : r + 2 ∈ B.born := by
        rw [hbn, List.mem_map]
        exact ⟨r, List.mem_range.mpr hr, Nat.add_comm 2 r⟩
      obtain ⟨hn, hle⟩ := hok _ (List.getElem_mem hr)
      unfold Win.addr
      cases hsc : ws[r].scr <;> rw [hsc] at hle
      · exact Kit.vwin_regionOk hb hro' hbn' hn hle
      · exact Kit.swin_regionOk hb hro' hbn' hn hle
  · rw [hr] at h h2
    rw [hbn, List.mem_map] at hbr hbr2
    obtain ⟨i, -, hi⟩ := hbr
    obtain ⟨j, -, hj⟩ := hbr2
    obtain rfl : i + 2 = r := (Nat.add_comm i 2).trans hi
    obtain rfl : j + 2 = r2 := (Nat.add_comm j 2).trans hj
    clear hi hj
    obtain ⟨hi, rfl, rfl⟩ := get h
    obtain ⟨hj, rfl, rfl⟩ := get h2
    obtain ⟨hni, hoi⟩ := hok _ (List.getElem_mem hi)
    obtain ⟨hnj, hoj⟩ := hok _ (List.getElem_mem hj)
    have hd : ws[i].Dis ws[j] := by
      have hp := List.pairwise_iff_getElem.mp hdis
      rcases Nat.lt_or_gt_of_ne (fun h => hne (by omega) : i ≠ j) with h' | h'
      · exact hp i j hi hj h'
      · have := hp j i hj hi h'
        unfold Win.Dis at this ⊢
        rcases this with h | h | h
        · exact .inl (Ne.symm h)
        · exact .inr (.inr h)
        · exact .inr (.inl h)
    unfold Win.Dis at hd
    unfold Win.addr Apart
    cases h1 : ws[i].scr <;> cases h2 : ws[j].scr <;> rw [h1] at hoi hd <;> rw [h2] at hoj hd <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hoi hoj ⊢ <;>
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    · rcases hd with hd | hd | hd
      · exact absurd rfl hd
      · omega
      · omega
    · omega
    · omega
    · rcases hd with hd | hd | hd
      · exact absurd rfl hd
      · omega
      · omega

/-- **A leaf into a cut with the windows `ws`**. -/
theorem leafW (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {A B : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st) (hcA : FrameCut A) (hcB : FrameCut B)
    (hro : B.ro = [1]) (hbd : B.bounds = []) (hdB : (0, 0, F) ∈ B.dirty) {ws : List Win}
    (hbn : B.born = (List.range ws.length).map (2 + ·)) (hm : Match (A.envAt k g st.data) Sy s.data)
    (hpc : s.pc = Host.addrOf (k + B.i)) {σ' : List (Nat × Sym)} {p : Nat}
    (hok : edgeOkF 18 σ' A B p Sy (writable A) = true)
    (hr : B.regions (gOf σ' (A.envAt k g st.data)) = winRs m0 ws) (hw : ∀ w ∈ ws, w.Ok m0 xs)
    (hdis : ws.Pairwise Win.Dis)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) s.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) s.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hQ : Q' (gOf σ' (A.envAt k g st.data)) s.data) :
    At2 k m0 F (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') (gOf σ' (A.envAt k g st.data)) s := by
  obtain ⟨hreg, hba⟩ := wins_regs hb hro hbn hr hw hdis
  exact Kit.next_at hb hS hA hcA hcB hdB hm hpc hok hreg hba hal (fun q hq => by rw [hbd] at hq; cases hq) hQ

/-- **The bytes a leaf keeps**: it writes the frame and `lim`. -/
theorem leaf_same (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) A P g st) (hcA : FrameCut A) (hm : Match (A.envAt k g st.data) Sy s.data)
    {lim : List (Nat × Nat × Nat)} (hwr : writesWithin Sy ((0, 0, F) :: lim) = true) (v1 v2 s1 s2 s3 s4 : Nat)
    (hl : ∀ q ∈ lim, LimOk m0 xs.length (reg m0 .rcx).toNat v1 v2 s1 s2 s3 s4 A g q) :
    Same m0 xs.length (reg m0 .rcx).toNat v1 v2 s1 s2 s3 s4 st.data.dmem s.data.dmem := by
  obtain ⟨hv, hs, hap⟩ := spaces hb
  -- a byte of the slice or the scratch that no written range holds
  have key : ∀ a, Kit.VS m0 a → (∀ q ∈ lim, ∀ b sz, (A.regions g)[q.1]? = some (b, sz) →
      ¬(b.toNat + q.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + q.2.2)) →
      s.data.dmem.get? a = st.data.dmem.get? a := by
    intro a ha hout
    refine hm.sameOutside_within hA.wf hwr a fun ⟨q, hq, b, sz, hbq, h1, h2⟩ => ?_
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (Kit.VS.ok (F := F) hb ha).2.1
        (Kit.dirty_frame hA hcA ⟨_, List.mem_singleton_self _, b, sz, hbq, h1, h2⟩ |>.ok hb hS).1
    · exact hout q hq b sz hbq ⟨h1, h2⟩
  -- a written range, by its offsets
  have adr : ∀ q ∈ lim, ∀ b sz, (A.regions g)[q.1]? = some (b, sz) → ∀ a : BitVec 64,
      b.toNat + q.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + q.2.2 →
      (∃ o, o + q.2.2 ≤ 32 * xs.length ∧ v1 ≤ o + q.2.1 ∧ o + q.2.2 ≤ v2 ∧
        (reg m0 .rdi).toNat + o + q.2.1 ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + o + q.2.2) ∨
      (∃ o, o + q.2.2 ≤ 32 * (reg m0 .rcx).toNat ∧
        (s1 ≤ o + q.2.1 ∧ o + q.2.2 ≤ s2 ∨ s3 ≤ o + q.2.1 ∧ o + q.2.2 ≤ s4) ∧
        (reg m0 .rdx).toNat + o + q.2.1 ≤ a.toNat ∧ a.toNat < (reg m0 .rdx).toNat + o + q.2.2) := by
    intro q hq b sz hbq a ⟨h1, h2⟩
    rcases hl q hq with ⟨o, sz', h, h3, h4, h5⟩ | ⟨o, sz', h, h3, h4⟩
    · rw [hbq] at h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
      exact .inl ⟨o, h3, h4, h5, h1, h2⟩
    · rw [hbq] at h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
      exact .inr ⟨o, h3, h4, h1, h2⟩
  refine ⟨fun j hj h => key _ (.inl ?_) fun q hq b sz hbq hin => ?_,
    fun j hj h h' => key _ (.inr ?_) fun q hq b sz hbq hin => ?_⟩
  · rw [hb.2.2.1, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · rcases adr q hq b sz hbq _ hin with ⟨o, h1, h2, h3, h4, h5⟩ | ⟨o, h1, h2, h3, h4⟩
    · rw [toNat_add_ofNat _ _ (by omega)] at h4 h5
      omega
    · rw [toNat_add_ofNat _ _ (by omega)] at h3 h4
      omega
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · rcases adr q hq b sz hbq _ hin with ⟨o, h1, h2, h3, h4, h5⟩ | ⟨o, h1, h2, h3, h4⟩
    · rw [toNat_add_ofNat _ _ (by omega)] at h4 h5
      omega
    · rw [toNat_add_ofNat _ _ (by omega)] at h3 h4
      omega

/-! ## The return -/

/-- A byte of the frame is of the entry's scratch stack. -/
theorem frame_scratch (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {a : BitVec 64} (ha : Kit.FrameByte F m0 a) :
    scratch m0 S a := by
  obtain ⟨hS0, -⟩ := hb.stack
  have h1 := ha.1
  have h2 := ha.2
  unfold scratch
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
  omega

/-- **What a leaf from a cut may have changed since the entry**, as `RtPost` names it. -/
theorem out_cases (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) A P g st)
    (hcA : FrameCut A) {a : BitVec 64}
    (h : InLim (A.envAt k g st.data) [(0, 0, F)] a ∨ Hv m0 g a ∨ Out σ S m0 a ∨ (m0.dmem.get? a).isNone) :
    σ.own a ∨ scratch m0 S a ∨ SlScr m0 xs.length a ∨ (m0.dmem.get? a).isNone := by
  obtain ⟨hS0, -⟩ := hb.stack
  have hvs : ∀ {a}, Kit.VS m0 a → SlScr m0 xs.length a := fun h => by rwa [Kit.VS, hb.2.2.1] at h
  rcases h with h | h | h | h
  · exact .inr (.inl (frame_scratch hb hS (Kit.dirty_frame hA hcA h)))
  · exact .inr (.inr (.inl (hvs h)))
  · rcases h with h | h | h
    · exact .inl h
    · refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)] at h ⊢
      omega
    · exact .inr (.inr (.inl (hvs h)))
  · exact .inr (.inr (.inr h))

/-- **From `x`**: the return. -/
theorem x_run (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (XQ xs m0)) g st) :
    Eventually (step1 Host.exe) (Done rt S σ xs m0) st := by
  obtain ⟨hdf, hinv, hhole, -, -, ys, hperm, hv⟩ := hA.p
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTable code) wX ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc okX
  have hw : writesWithin wX.S0 [(0, 0, F)] = true := by
    have h := okX
    simp only [exitOk, Bool.and_eq_true] at h
    exact h.2
  have hso := hm.sameOutside_within hA.wf hw
  have hfr : ∀ {a}, InLim (x.envAt k g st.data) [(0, 0, F)] a → Kit.FrameByte F m0 a :=
    fun h => Kit.dirty_frame hA frameCut_x h
  have hn := hb.2.2.1
  have hend := hb.v_end
  have hv' : ElemsAt EntAt 32 s.data.dmem (reg m0 .rdi) ys := by
    refine ElemsAt.of_eq entAt_local hv fun i hi => hso _ fun h => ?_
    rw [hperm.length_eq] at hi
    refine (Kit.VS.ok (F := F) hb (.inl ?_)).2.1 ((hfr h).ok hb hS).1
    rw [inRange_iff (by rw [hn]; omega), toNat_add_ofNat _ _ (by omega), hn]
    omega
  refine ⟨e1, e2, ys, ?_, hv', hperm, (ProverAsm.Bus.X64.Coarsen.df_leaf hm).trans hdf,
    hhole.trans (HoleKept.of_sameOutside hso fun a ha => hA.kept _ ((hfr ha).ok hb hS).2.1), hA.kept.trans (hm.kept_ro hA.wf)⟩
  refine LibcWitness.rtPost_frame hb.1 e3 (hA.kept.trans (hm.kept_ro hA.wf))
    (rt.inv_frame σ _ _ hinv fun a ha => hso a fun h => ((hfr h).ok hb hS).2.2.1 ha)
    (e4.mono fun a h => out_cases hb hS hA frameCut_x ?_) fun l hl i hi h => ?_
  · rcases h with h | h
    · obtain ⟨q, hq, rest⟩ := h
      rcases List.mem_append.mp hq with hq | hq
      · obtain rfl := frameCut_x.2 q hq
        exact .inl ⟨_, List.mem_singleton_self _, rest⟩
      · exact .inl ⟨q, hq, rest⟩
    · exact .inr h
  · obtain ⟨hR, -⟩ := hb.regions
    exact h.elim (fun h => (hR _ (List.mem_cons_self ..)).2.2 l hl i hi h)
      fun h => (hR _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2 l hl i hi h

end

/-! ## Entries as words -/

/-- The words `vs` are the entry `e`'s. -/
def EvalE [Kraken.Labels] (E : Env) (vs : List Sym) (e : Ent) : Prop :=
  (vs.getD 0 (.lit 0)).eval E = BitVec.ofNat 64 e.1 ∧ (vs.getD 1 (.lit 0)).eval E = BitVec.ofNat 64 e.2.1 ∧
    (vs.getD 2 (.lit 0)).eval E = BitVec.ofNat 64 e.2.2.1 ∧ (vs.getD 3 (.lit 0)).eval E = BitVec.ofNat 64 e.2.2.2

section
variable [Kraken.Labels] {E : Env}

/-- **An entry a leaf wrote**: its four words at the byte `o` of region `r`. -/
theorem ent_put {Sy : SState} {m : MachineData} (hm : Match E Sy m) {r o n : Nat} {b : BitVec 64}
    (hr : E.regions[r]? = some (b, n)) (hn : o + 32 ≤ n) {vs : List Sym} (hw : PutOk r o vs Sy = true) {e : Ent}
    (hv : EvalE E vs e) (he : EntW e) : EntAt m.dmem (b + BitVec.ofNat 64 o) e := by
  have word : ∀ j < 4, ∀ x : Nat, x < 2 ^ 64 → (vs.getD j (.lit 0)).eval E = BitVec.ofNat 64 x →
      UsizeAt m.dmem (b + BitVec.ofNat 64 (o + 8 * j)) x := by
    intro j hj x hx h
    have u := ProverAsm.Bus.X64.Coarsen.usize_leaf (off := o + 8 * j) hm hr (by omega) fun t ht =>
      beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hw j (List.mem_range.mpr hj)) t (List.mem_range.mpr ht))
    rwa [h, ofNat_toNat' hx] at u
  refine ⟨word 0 (by decide) _ he.1 hv.1, ?_, ?_, ?_⟩
  · have := word 1 (by decide) _ he.2.1 hv.2.1
    rw [off, addr_add]
    exact this
  · have := word 2 (by decide) _ he.2.2.1 hv.2.2.1
    rw [off, addr_add]
    exact this
  · have := word 3 (by decide) _ he.2.2.2 hv.2.2.2
    rw [off, addr_add]
    exact this

/-- **The words of an entry in a region.** -/
theorem lds_eval {r o n : Nat} {b : BitVec 64} (hr : E.regions[r]? = some (b, n)) {e : Ent}
    (h : EntAt E.mem0 (b + BitVec.ofNat 64 o) e) : EvalE E (lds r o) e := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [off, addr_add] at h1 h2 h3
  exact ⟨ProverAsm.Bus.X64.Coarsen.load_usize hr h0, ProverAsm.Bus.X64.Coarsen.load_usize hr h1,
    ProverAsm.Bus.X64.Coarsen.load_usize hr h2, ProverAsm.Bus.X64.Coarsen.load_usize hr h3⟩

/-- An entry's key in a region. -/
theorem key_eval {r n : Nat} {b : BitVec 64} (hr : E.regions[r]? = some (b, n)) {o : Nat} {e : Ent}
    (h : EntAt E.mem0 (b + BitVec.ofNat 64 o) e) : E.load r (o + 24) 8 = BitVec.ofNat 64 (key e) :=
  (lds_eval hr h).2.2.2

/-- **The words of the entry a comparison picks.** -/
theorem ites_eval {c : SBool} {r r' : Nat} {e e' : Ent} (h : EvalE E (lds r 0) e) (h' : EvalE E (lds r' 0) e') :
    EvalE E (ites c r r') (if c.eval E = true then e else e') := by
  cases hc : c.eval E
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show (if c.eval E = true then (ld r 0).eval E else (ld r' 0).eval E) = _
      rw [hc]; exact h'.1
    · show (if c.eval E = true then (ld r 8).eval E else (ld r' 8).eval E) = _
      rw [hc]; exact h'.2.1
    · show (if c.eval E = true then (ld r 16).eval E else (ld r' 16).eval E) = _
      rw [hc]; exact h'.2.2.1
    · show (if c.eval E = true then (ld r 24).eval E else (ld r' 24).eval E) = _
      rw [hc]; exact h'.2.2.2
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show (if c.eval E = true then (ld r 0).eval E else (ld r' 0).eval E) = _
      rw [hc]; exact h.1
    · show (if c.eval E = true then (ld r 8).eval E else (ld r' 8).eval E) = _
      rw [hc]; exact h.2.1
    · show (if c.eval E = true then (ld r 16).eval E else (ld r' 16).eval E) = _
      rw [hc]; exact h.2.2.1
    · show (if c.eval E = true then (ld r 24).eval E else (ld r' 24).eval E) = _
      rw [hc]; exact h.2.2.2

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs
