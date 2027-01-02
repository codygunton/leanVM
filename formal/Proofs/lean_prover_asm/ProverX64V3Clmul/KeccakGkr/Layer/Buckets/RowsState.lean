module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.PayState
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.RowVal

/-!
# A digit's nibble sums on the machine (x86-64): what its walks start from

The definitions and facts of `Rows` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverAsm.Runtime hiding Conf Placed
open ProverAsm.Runtime.X64 (Conf)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)
open ProverAsm.Model.KeccakGkr.Callees

@[expose] public section

/-- **The groups' tables**: `order` at `oa`, `starts` at `sa`, `24` digits each. -/
structure Grp [Host] (L : Lay) (S' : Nat) (C : Conf) (d0 : DataMem) (oa sa : BitVec 64) (ord st : ℕ → ℕ → ℕ) : Prop where
  ro : Rg L S' C d0 oa 76800
  rs : Rg L S' C d0 sa 12336
  o : ∀ dg < 24, ∀ p < 1600, wordOf d0 (oa + BitVec.ofNat 64 (3200 * dg + 2 * p)) 2 = ord dg p
  s : ∀ dg < 24, ∀ v < 257, wordOf d0 (sa + BitVec.ofNat 64 (514 * dg + 2 * v)) 2 = st dg v
  ok : ∀ dg < 24, (∀ v < 256, st dg v ≤ st dg (v + 1)) ∧ st dg 256 ≤ 1600 ∧ ∀ p < 1600, ord dg p < 1600

/-- **The registers in digit `dg`.** -/
structure DigR (L : Lay) (oa sa rb : BitVec 64) (dg : Nat) (m : MachineData) : Prop where
  rbp : reg m .rbp = rb
  r12 : reg m .r12 = L.pl
  r13 : reg m .r13 = L.pl
  r14 : reg m .r14 = BitVec.ofNat 64 1
  rbx : reg m .rbx = oa + BitVec.ofNat 64 (3200 * dg)
  r15 : reg m .r15 = sa + BitVec.ofNat 64 (514 * dg)

/-- **The payload `p` in the registers `l`.** -/
def VAt (l : List RegMm) (m : MachineData) (p : Part) : Prop := ∀ w < 24, lane64 (m.zmms.get512 (l.getD (w / 4) .mm0)) (w % 4) = BitVec.ofNat 64 (p w)

/-- The low nibbles' sums, from `RSP + 1280`. -/
def LowAt (L : Lay) (lo : ℕ → Part) (d : DataMem) : Prop := ∀ l < 16, ∀ w < 24, L.w d 0 (1280 + 192 * l + 8 * w) = BitVec.ofNat 64 (lo l w)

/-- The first `n` high nibbles' sums, from `RSP + 7648`. -/
def HiAt (L : Lay) (hi : ℕ → Part) (n : Nat) (d : DataMem) : Prop := ∀ h < n, ∀ w < 24, L.w d 0 (7648 + 192 * h + 8 * w) = BitVec.ofNat 64 (hi h w)

/-- The registers but those of `l` and RSP are kept. -/
def Kr (l : List Reg64) (m m' : MachineData) : Prop := ∀ g, g ≠ .rsp → l.contains g = false → reg m' g = reg m g

end

public section

theorem Grp.st_le [Host] {L : Lay} {S' : Nat} {C : Conf} {d0 : DataMem} {oa sa : BitVec 64} {ord st : ℕ → ℕ → ℕ} (G : Grp L S' C d0 oa sa ord st) {dg : Nat} (hd : dg < 24) :
    ∀ n v, v + n = 256 → st dg v ≤ 1600
  | 0, v, h => by obtain rfl : v = 256 := by omega
                  exact (G.ok dg hd).2.1
  | n + 1, v, h => Nat.le_trans ((G.ok dg hd).1 v (by omega)) (G.st_le hd n (v + 1) (by omega))

theorem DigR.keep {L : Lay} {oa sa rb : BitVec 64} {dg : Nat} {m m' : MachineData} (h : DigR L oa sa rb dg m) {l : List Reg64} (hk : Kr l m m')
    (hl : ([Reg64.rbp, .r12, .r13, .r14, .rbx, .r15].all fun g ↦ !l.contains g) = true) : DigR L oa sa rb dg m' := by
  have e : ∀ g ∈ [Reg64.rbp, .r12, .r13, .r14, .rbx, .r15], reg m' g = reg m g := fun g hg ↦ hk g (by rintro rfl; simp at hg) (by
    have := List.all_eq_true.1 hl g hg
    simpa using this)
  exact ⟨(e _ (by simp)).trans h.rbp, (e _ (by simp)).trans h.r12, (e _ (by simp)).trans h.r13, (e _ (by simp)).trans h.r14, (e _ (by simp)).trans h.rbx,
    (e _ (by simp)).trans h.r15⟩

theorem partAdd_comm (a b : Part) : partAdd a b = partAdd b a := funext fun _ ↦ Nat.xor_comm _ _

section
variable [Host] {L : Lay} {S' k : Nat} {C : Conf} {d0 : DataMem} {oa sa rb : BitVec 64} {ord st : ℕ → ℕ → ℕ}
variable {T : Tp} {rs : List Rk} {ret : BitVec 64} {m : MachineData} {lf : Leaf} {sx : MachineState}

theorem Lf.kr (h : Lf k T L rs ret m lf sx) {l : List Reg64} (hk : keepBut lf.S l = true) : Kr l m sx.data := fun g hg hl ↦ by
  have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hk).2 g (mem_allRegs g)
  simp only [hl, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at this
  exact h.reg (this.resolve_left fun e ↦ hg (Reg64.eq_of_beq e))

omit [Host] in
theorem keepBut_rsp {S : SState} {l : List Reg64} (hk : keepBut S l = true) : S.reg .rsp = some (.ptr 0 0) := by
  simpa using (Bool.and_eq_true_iff.1 hk).1

/-- A word of a payload in registers, after a walk. -/
theorem Lf.vat (h : Lf k T L rs ret m lf sx) {l : List RegMm} (hk : vKn lf.S l = true) (hl : l.length = 6) {w : Nat} (hw : w < 24) :
    lane64 (sx.data.zmms.get512 (l.getD (w / 4) .mm0)) (w % 4) = (vW lf.S l w).eval (T.env L rs m ret) := by
  have hm : l.getD (w / 4) .mm0 ∈ l := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  obtain ⟨ls, e⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hk _ hm)
  rw [h.lane e (by omega), vW, e]
  rfl

/-- A walk's end, its registers by `keepBut`. -/
theorem Lf.at' (h : Lf k T L rs ret m lf sx) {i : Nat} (hs : lf.stop = .at i) {l : List Reg64} (hk : keepBut lf.S l = true) (hdf : m.df = false) (hl : Live L S' d0 m.dmem)
    {lim : List (Nat × Nat × Nat)} (hc : Chg L S' lim m.dmem sx.data.dmem) (hlim : LimOk lim) : At L S' k d0 i sx := h.at hs (keepBut_rsp hk) hdf hl hc hlim

omit [Host] in
theorem limNil_ok : LimOk [] := fun _ h ↦ (nomatch h)

omit [Host] in
theorem limLow_ok : LimOk [(0, 1280, 4352)] := fun p hp ↦ by obtain rfl := List.mem_singleton.1 hp; exact ⟨by decide, by decide⟩

omit [Host] in
theorem limHi_ok : LimOk [(0, 7648, 10720)] := fun p hp ↦ by obtain rfl := List.mem_singleton.1 hp; exact ⟨by decide, by decide⟩

/-- What a digit's nibble sums write. -/
abbrev limNib : List (Nat × Nat × Nat) := [(0, 1280, 4352), (0, 7648, 10720)]

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
