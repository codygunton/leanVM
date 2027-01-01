module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Calls
public import ProverX64V3Clmul.Whir.Open.Nums
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Eval
public import ProverX64V3Clmul.KeccakGkr.RowsSums.SlotKit
public import ProverAsm.Runtime.X64.NullFrom
import Elf.X64.Sym.ReplaceLow

/-!
# The walk of a function that allocates: an edge from its facts

- `Good`: the facts of a cut give its regions and its aliases. `HAt.to`: a walk's leaf at such a cut, from the cut's facts.
- `HAt.wrote`, `HAt.load`: the bytes that a leaf wrote, and the value of a load.
- `Hp.post`: what the function did, in the words of a contract.
-/

namespace ProverX64V3Clmul.Whir.Open.HeapWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.ChunkWalk (toNat_off)

@[expose] public section

/-- **The facts `F` of cut `B` give its regions and its aliases.** -/
def Good [Host] (x : Fx) (k : Nat) (B : Cut2) (new : List (BitVec 64 × Nat)) (F : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g d, F g d → Hp x new d → Regs x B new g ∧ AliasOk k B g d

/-- The number of index `i` of a list at `b`, as an address. -/
abbrev at8 (b : BitVec 64) (i : Nat) : BitVec 64 := b + BitVec.ofNat 64 (8 * i)

end

public section

theorem allOf_get {α : Type} {P : α → Prop} : ∀ {l : List α}, AllOf P l → ∀ a ∈ l, P a
  | _ :: _, h, _, .head _ => h.1
  | _ :: _, h, _, .tail _ hm => allOf_get h.2 _ hm

/-- A part of a region. -/
theorem In.part {X : BitVec 64 → Prop} {b : BitVec 64} {n o k : Nat} (h : In X b n) (hk : o + k ≤ n) (h0 : 0 < k) : In X (b + BitVec.ofNat 64 o) k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h0, fun i hi ↦ by rw [shift_add]; exact h3 _ (by omega)⟩
  unfold NoWrap at h1 ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem In.noWrap {X : BitVec 64 → Prop} {b : BitVec 64} {n : Nat} (h : In X b n) : NoWrap b n := h.1

/-- A part of a block of the function's. -/
theorem Bl.part {new : List (BitVec 64 × Nat)} {c : BitVec 64 × Nat} (hc : c ∈ new) {o n : Nat} (h : o + n ≤ c.2) (h0 : 0 < n) : Bl new (c.1 + BitVec.ofNat 64 o) n :=
  ⟨c, hc, o, rfl, h, h0⟩

/-- **The regions of a cut of this shape**, each by its fact. -/
theorem Shape.good [Kraken.Labels] {x : Fx} {new : List (BitVec 64 × Nat)} {d : MachineData} {L : Lay} {rd rb ow : List (Nat × Nat)} {B : Cut2} {g : Nat → BitVec 64}
    (hs : Shape L rd rb ow B) (hF : L.F = x.F) (hal : ∀ o ∈ L.al, (o + 8) % 16 = 0) (hx : Ok x) (hp : Hp x new d) (h1 : AllOf (fun p ↦ In x.Rd (g p.1) p.2) (L.ro ++ rd))
    (h2 : AllOf (fun p ↦ Bl new (g p.1) p.2) rb) (h3 : AllOf (fun p ↦ In x.Wr (g p.1) p.2 ∨ Bl new (g p.1) p.2) ow)
    (h4 : ow.Pairwise fun p p' ↦ Apart (g p.1) p.2 (g p'.1) p'.2) (h5 : AllOf (fun p ↦ AllOf (fun p' ↦ Apart (g p.1) p.2 (g p'.1) p'.2) rb) ow) : Regs x B new g :=
  hs.regs hF hal hx hp (allOf_get h1) (allOf_get h2) (allOf_get h3) h4 fun p hp p' hp' ↦ allOf_get (allOf_get h5 p hp) p' hp'

section
variable [Host] {x : Fx} {k : Nat} {A B : Cut2} {new : List (BitVec 64 × Nat)} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 st' : MachineState}

/-- **A walk's leaf at the cut `B`**, from `B`'s facts. -/
theorem HAt.to (h : HAt x k A new P g st) (hx : Ok x) (hG : Good x k B new P') {F : Nat} (hF : x.F = F) {S : SState} {cs : List (SBool × Bool)}
    (hl : (⟨cs, S, .at B.i⟩ : Leaf).Holds (A.envAt k g st.data) k st') {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeC F σ A B S lim = true)
    (hP : Hp x new st'.data → Same x new st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) lim) → P' (gOf σ (A.envAt k g st.data)) st'.data) :
    HAt x k B new P' (gOf σ (A.envAt k g st.data)) st' := by
  subst hF
  obtain ⟨h1, h2, h3, h4, h5⟩ := edgeC_spec hok
  obtain ⟨hp, hs⟩ := h.leaf hx hl.1 h4 h3
  obtain ⟨hR, ha⟩ := hG _ _ (hP hp hs) hp
  exact h.edge hx hl.1 hl.2.2 hok (fun _ ↦ hR) ha hP

/-- **The bytes that a leaf wrote.** -/
theorem HAt.wrote {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {r o sz : Nat} {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, sz)) (ho : o + 8 ≤ sz)
    {v : Sym} (hf : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    ∀ i < 8, st'.data.dmem.get? (b + BitVec.ofNat 64 (o + i)) = some (NativeRustcX64.Sym.byteOf (v.eval (A.envAt k g st.data)) i) := fun i hi ↦ by
  rw [hm.mem r b sz hb (o + i) (by omega), memByte, hf i hi]

/-- **A word that a leaf wrote.** -/
theorem HAt.wroteW {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {r o sz : Nat} {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, sz)) (ho : o + 8 ≤ sz)
    {v : Sym} (hf : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) : WordAt st'.data.dmem (b + BitVec.ofNat 64 o) 8 (v.eval (A.envAt k g st.data)).toNat :=
  ChunkWalk.wordAt_of_bytes fun i hi ↦ by rw [shift_add]; exact HAt.wrote hm hb ho hf i hi

/-- **A known word of a cut that a leaf leaves.** -/
theorem HAt.known (h : HAt x k A new P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {w : Write} (hw : w ∈ A.words) (h8 : w.n = 8) {b : BitVec 64} {sz : Nat}
    (hb : (A.regions g)[w.r]? = some (b, sz)) (ho : w.off + 8 ≤ sz) (hf : ∀ i < 8, findWrite w.r (w.off + i) S.mem = none) :
    WordAt st'.data.dmem (b + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k g st.data)).toNat :=
  ChunkWalk.wordAt_of_bytes fun i hi ↦ by
    rw [shift_add, hm.mem w.r b sz hb (w.off + i) (by omega), memByte, hf i hi]
    have := h.at2.m.known w hw i (by omega)
    rwa [Env.base_eq (show (A.envAt k g st.data).regions[w.r]? = some (b, sz) from hb)] at this

omit [Host] in
/-- **A load of a cut's region.** -/
theorem load_reg [Kraken.Labels] {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {ret b : BitVec 64} {r o sz : Nat} (hb : (A.regions g)[r]? = some (b, sz)) :
    (Sym.load r o 8).eval (A.env g d ret) = BitVec.ofNat 64 (wordOf d.dmem (b + BitVec.ofNat 64 o) 8) := by
  have : (A.env g d ret).base r = b := Env.base_eq hb
  exact load_num (env := A.env g d ret) (by rw [this])

/-- A cut's region, and the alias of an address that is `o` bytes from it. -/
theorem al {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {r sz i j : Nat} {b a p : BitVec 64} {o : Int} (hb : (B.regions g)[r]? = some (b, sz)) (ha : a = at8 p j) (hp : b = at8 p i)
    (ho : (8 * i : Nat) + o = (8 * j : Nat)) : a = (B.envAt k g d).base r + BitVec.ofInt 64 o := by
  rw [show (B.envAt k g d).base r = b from Env.base_eq hb]
  exact KeccakGkr.RowsSums.alias_eq ha hp ho

/-- The aliases of a cut, each by its fact. -/
theorem aliasOk {B : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    (h : AllOf (fun q : Sym × Nat × Int ↦ q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2) B.aliases) : AliasOk k B g d := allOf_get h

omit [Host] in
theorem at8_zero (b : BitVec 64) : b = at8 b 0 := (BitVec.add_zero _).symm

/-! ## A refused allocation, by its call -/

/-- **A call of `malloc`**, its answer with the call that gave it. -/
theorem HAt.mallocN (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" i)) {S0 : Nat} (hlib : MallocSpec x.rt S0) (hS : S0 + x.F ≤ x.S)
    (hs : S.reg .rsp = some (.ptr 0 0)) (hsB : B.S.reg .rsp = some (.ptr 0 (8 : Nat))) {n : Nat} (hn : (reg st1.data .rdi).toNat = n) (h0 : 0 < n) (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {lim : List (Nat × Nat × Nat)} (hok : callC x.F σ res A B S lim [] = true) {P' : List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hB : ∀ (d2 : MachineData) new', Got new new' (reg d2 .rax) n → Hp x new' d2 → Same x new st.data.dmem d2.dmem (InLim (A.envAt k g st.data) lim) →
      Regs x B new' (gC σ res [] (A.envAt k g st.data) d2) ∧ AliasOk k B (gC σ res [] (A.envAt k g st.data) d2) d2 ∧ P' new' (gC σ res [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ new', HAt x k B new' (P' new') (gC σ res [] (A.envAt k g st.data) st2.data) st2) ∧ CallAnswered "malloc" st1 st2 (reg st2.data .rax)) st1 := by
  refine (eventually_reaches (h.malloc hx hm hpc (Stp := fun _ ↦ False) hlib hS hs hn h0 hi hok hB)).mono fun st2 ⟨h2, hr⟩ ↦ ?_
  obtain ⟨new', h2⟩ := h2.resolve_right id
  refine ⟨⟨new', h2⟩, st1, .refl _, hpc.1, ?_, hr, ?_, rfl⟩
  · rw [hpc.2, h2.at2.pc, hi]
  · rw [h2.rspB hsB, h.rsp hm hs]

end

/-! ## What the function did -/

section
variable [Kraken.Labels] {x : Fx} {new : List (BitVec 64 × Nat)} {d : MachineData}

/-- **The function's effect on the runtime**, when it was given no block: it wrote `x.Wr`, and its blocks are new. -/
theorem Hp.post (h : Hp x new d) (hx : Ok x) (hg : x.gv = []) (hr : ∀ r, calleeSaved r = true → d.regs.get64 r = x.m0.regs.get64 r)
    (hs : SameOutside x.m0.dmem d.dmem (fun q ↦ x.σ0.own q ∨ scratch x.m0 x.S q ∨ x.Wr q ∨ (x.m0.dmem.get? q).isNone ∨ ProverAsm.Statement.Commit.X64.InRegions x.gv q)) :
    ∃ σ', RtPost x.rt x.S x.σ0 σ' x.Wr x.m0 d ∧ NoGift x.σ0 σ' x.m0 ∧ ProverAsm.Statement.TranscriptTier.LiveSwap x.σ0 σ' [] new ∧
      ∀ c ∈ new, ProverAsm.Statement.Commit.X64.Fresh x.S x.σ0 σ' x.m0 d c.1 c.2 := by
  obtain ⟨⟨σ, hh⟩, hdf⟩ := id h
  have hn : ∀ {q}, ¬ ProverAsm.Statement.Commit.X64.InRegions x.gv q := fun ⟨r, hr, _⟩ ↦ by rw [hg] at hr; cases hr
  have hb : ∀ {q}, HeapBase x.σ0 x.m0 x.gv q → x.σ0.own q ∨ (x.m0.dmem.get? q).isNone := fun hq ↦ hq.imp_right fun hq ↦ hq.resolve_right hn
  refine ⟨σ, ⟨⟨hr, fun p hp hm ↦ hh.kept p (fun hq ↦ hq.elim (fun hq ↦ hp (.inl hq)) hn) hm⟩, hh.rtAt.1, hh.rtAt.2.1, fun q hq ↦ hs q fun h' ↦ hq ?_,
    fun q hq ↦ (hb (hh.own q hq)).imp_right .inl, hh.rtAt.2.2, hh.thr⟩, fun q hq ↦ hb (hh.own q hq), by rw [← hg]; exact hh.live, fun c hc ↦ ⟨⟨fun i hi ↦ (h.byte hc (inRange_lt hi)).1,
      h.noWrap hc, fun i hi ↦ ⟨(hb (h.byte hc (inRange_lt hi)).2).imp_right .inl, (hh.blk hc (inRange_lt hi)).2, fun hs ↦ (hx.base_off (h.byte hc (inRange_lt hi)).2).1 (.inl hs)⟩⟩,
      hh.mem_live hc, fun hl ↦ hh.fresh c hc ⟨hl, by rw [hg]; exact List.not_mem_nil⟩⟩⟩
  rcases h' with h' | h' | h' | h' | h'
  · exact .inl h'
  · exact .inr (.inl h')
  · exact .inr (.inr (.inl h'))
  · exact .inr (.inr (.inr h'))
  · exact absurd h' hn

end

/-! ## Numbers -/

section
variable [Kraken.Labels] {E : Env} {a b : Sym} {m n : Nat}

/-- A ghost that is a number. -/
theorem gv {g : Nat → BitVec 64} {j : Nat} (h : g j = BitVec.ofNat 64 m) (hE : E.vars = g := by rfl) : (Sym.var j).eval E = BitVec.ofNat 64 m := by subst hE; exact h

/-- An address: a ghost and a number. -/
theorem gp {g : Nat → BitVec 64} {j : Nat} {p : BitVec 64} (h : g j = p) (ha : a.eval E = BitVec.ofNat 64 m) (hE : E.vars = g := by rfl) :
    (Sym.bin .add .W64 (.var j) a).eval E = p + BitVec.ofNat 64 m := by
  subst hE
  have := KeccakGkr.RowsSums.pv_add (E := E) (a := .var j) (KeccakGkr.RowsSums.pv_zero h) ha
  rwa [Nat.zero_add] at this

/-- An address: a ghost and a number of words. -/
theorem gp8 {g : Nat → BitVec 64} {j : Nat} {p : BitVec 64} (h : g j = p) (ha : a.eval E = BitVec.ofNat 64 m) (hE : E.vars = g := by rfl) :
    (Sym.bin .add .W64 (.var j) (.bin .mul .W64 a (.lit 8))).eval E = p + BitVec.ofNat 64 (8 * m) := by
  rw [Nat.mul_comm]
  exact gp h (KeccakGkr.RowsSums.nv_mul ha 8) hE

/-- An address further on. -/
theorem gq {g : Nat → BitVec 64} {j n : Nat} {p : BitVec 64} (h : g j = p + BitVec.ofNat 64 m) (hE : E.vars = g := by rfl) :
    (Sym.bin .add .W64 (.var j) (.lit n)).eval E = p + BitVec.ofNat 64 (m + n) := by
  subst hE
  exact KeccakGkr.RowsSums.pv_add (E := E) (a := .var j) h (KeccakGkr.RowsSums.nv_lit n)

/-- An address further back. -/
theorem gqn {g : Nat → BitVec 64} {j c : Nat} {p : BitVec 64} (h : g j = p + BitVec.ofNat 64 m) (hc : c ≤ m) (h64 : c ≤ 2 ^ 64) (hE : E.vars = g := by rfl) :
    (Sym.bin .add .W64 (.var j) (.lit (2 ^ 64 - c))).eval E = p + BitVec.ofNat 64 (m - c) := by
  subst hE
  exact KeccakGkr.RowsSums.pv_neg (E := E) (a := .var j) h hc h64

omit [Kraken.Labels] in
/-- Two addresses of one block. -/
theorem addr_inj {p : BitVec 64} {i j : Nat} (hi : p.toNat + i < 2 ^ 64) (hj : p.toNat + j < 2 ^ 64) : p + BitVec.ofNat 64 i = p + BitVec.ofNat 64 j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have := congrArg BitVec.toNat h
  rw [toNat_add_ofNat _ _ hi, toNat_add_ofNat _ _ hj] at this
  omega

/-- Two addresses compared. -/
theorem addr_eq {p : BitVec 64} {i j : Nat} (ha : a.eval E = p + BitVec.ofNat 64 i) (hb : b.eval E = p + BitVec.ofNat 64 j) (hi : p.toNat + i < 2 ^ 64) (hj : p.toNat + j < 2 ^ 64) :
    (SBool.cmp .eq .W64 a b).eval E = decide (i = j) := by
  rw [ChunkWalk.ev_eq, ha, hb, decide_eq_decide]
  exact addr_inj hi hj

/-- The same, the number first. -/
theorem gq' {g : Nat → BitVec 64} {j n : Nat} {p : BitVec 64} (h : g j = p + BitVec.ofNat 64 m) (hE : E.vars = g := by rfl) :
    (Sym.bin .add .W64 (.lit n) (.var j)).eval E = p + BitVec.ofNat 64 (n + m) := by
  subst hE
  exact KeccakGkr.RowsSums.pv_add' (E := E) (b := .var j) (KeccakGkr.RowsSums.nv_lit n) h

/-- A right shift by a number below `64`, as `shrx` and `vpsrlvq` make it. -/
theorem nv_shrv (ha : a.eval E = BitVec.ofNat 64 m) (hb : b.eval E = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 64) :
    (Sym.bin .shr .W64 a b).eval E = BitVec.ofNat 64 (m >>> n) := by
  have := KeccakGkr.RowsSums.nv_shr (E := E) ha hm hn
  rw [Nat.shiftRight_eq_div_pow, ← this]
  show BinOp.apply .shr .W64 _ (b.eval E) = BinOp.apply .shr .W64 _ (BitVec.ofNat 64 n)
  rw [hb]

/-- A left shift by a number below `64`, as `shlx` makes it. -/
theorem nv_shlv (ha : a.eval E = BitVec.ofNat 64 m) (hb : b.eval E = BitVec.ofNat 64 n) (hn : n < 64) : (Sym.bin .shl .W64 a b).eval E = BitVec.ofNat 64 (m * 2 ^ n) := by
  have := KeccakGkr.RowsSums.nv_shl (E := E) ha hn
  rw [← this]
  show BinOp.apply .shl .W64 _ (b.eval E) = BinOp.apply .shl .W64 _ (BitVec.ofNat 64 n)
  rw [hb]

/-- A lane of `vpsrlvq`. -/
theorem nv_lane (ha : a.eval E = BitVec.ofNat 64 m) (hb : b.eval E = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 64) :
    (Sym.ite (.cmp .ult .W64 b (.lit 64)) (.bin .shr .W64 a b) (.lit 0)).eval E = BitVec.ofNat 64 (m >>> n) := by
  rw [KeccakGkr.RowsSums.nv_ite (KeccakGkr.RowsSums.nv_lt hb (KeccakGkr.RowsSums.nv_lit 64) (by omega) (by decide)) (nv_shrv ha hb hm hn) (KeccakGkr.RowsSums.nv_lit 0),
    ite_eq_left hn]

theorem nv_and2 (ha : a.eval E = BitVec.ofNat 64 m) (hb : b.eval E = BitVec.ofNat 64 n) : (Sym.bin .and .W64 a b).eval E = BitVec.ofNat 64 (m &&& n) := by
  show BinOp.apply .and .W64 (a.eval E) (b.eval E) = _
  rw [ChunkWalk.and64, ha, hb, BitVec.ofNat_and]

/-- A number added as the subtraction of its negative. -/
theorem nv_subneg (ha : a.eval E = BitVec.ofNat 64 m) {c : Nat} (hc : 0 < c) (h64 : c ≤ 2 ^ 64) : (Sym.bin .sub .W64 a (.lit (2 ^ 64 - c))).eval E = BitVec.ofNat 64 (m + c) := by
  show BinOp.apply .sub .W64 (a.eval E) (BitVec.ofNat 64 (2 ^ 64 - c)) = _
  rw [ChunkWalk.sub64, ha]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A number taken away as the sum with its negative. -/
theorem nv_neg (ha : a.eval E = BitVec.ofNat 64 m) {c : Nat} (hc : c ≤ m) (h0 : 0 < c) (h64 : c ≤ 2 ^ 64) :
    (Sym.bin .add .W64 a (.lit (2 ^ 64 - c))).eval E = BitVec.ofNat 64 (m - c) := by
  show BinOp.apply .add .W64 (a.eval E) (BitVec.ofNat 64 (2 ^ 64 - c)) = _
  rw [ChunkWalk.add64, ha]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [Kraken.Labels] in
theorem isT {p : Prop} [Decidable p] {e : Bool} (h : e = decide p) (c : e = true) : p := of_decide_eq_true (h.symm.trans c)

omit [Kraken.Labels] in
theorem isF {p : Prop} [Decidable p] {e : Bool} (h : e = decide p) (c : e = false) : ¬p := of_decide_eq_false (h.symm.trans c)

omit [Kraken.Labels] in
/-- **A mask that clears low bits.** -/
theorem mask_eq {n k j : Nat} (hn : n < 2 ^ (k + j)) : n &&& (2 ^ k * (2 ^ j - 1)) = 2 ^ k * (n / 2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h : k ≤ i
  · by_cases h' : i - k < j
    · simp [h, h', Nat.sub_add_cancel h]
    · have : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h, Nat.sub_add_cancel h, this]
  · simp [h]

/-- The parity of a number, as `testb $1` reads it. -/
theorem nv_odd (ha : a.eval E = BitVec.ofNat 64 m) : (SBool.cmp .eq .W8 (.bin .and .W8 a (.lit 1)) (.lit 0)).eval E = decide (m % 2 = 0) := by
  have h1 := KeccakGkr.RowsSums.nv_and (w := .W8) (m := 1) ha (by decide) (by decide)
  have h2 : m &&& 1 = m % 2 := Nat.and_one_is_mod m
  rw [KeccakGkr.RowsSums.nv_eq8 h1 (KeccakGkr.RowsSums.nv_lit 0) (by omega) (by decide), h2]

/-- **Two bytes that `seta` made, both of false conditions**, `or`ed and tested. -/
theorem nv_over (x y : Sym) {c c' : SBool} (hc : c.eval E = false) (hc' : c'.eval E = false) :
    (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 x (.ite c (.lit 1) (.lit 0))) (.bin .merge .W8 y (.ite c' (.lit 1) (.lit 0)))) (.lit 0)).eval E = true := by
  show CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 (x.eval E) (if c.eval E then 1#64 else 0#64)) (BinOp.apply .merge .W8 (y.eval E) (if c'.eval E then 1#64 else 0#64))) 0#64 = true
  rw [hc, hc']
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, Bool.false_eq_true, ite_false]
  rw [setWidth_replaceLow, setWidth_replaceLow]
  decide

/-- `seta`'s condition. -/
@[expose] def over (a b : Sym) : SBool := .and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))

theorem over_f (ha : a.eval E = BitVec.ofNat 64 m) (hb : b.eval E = BitVec.ofNat 64 n) (hm : m ≤ n) (hn : n < 2 ^ 64) : (over a b).eval E = false := by
  have h1 := KeccakGkr.RowsSums.nv_not (KeccakGkr.RowsSums.nv_lt ha hb (by omega) hn)
  have h2 := KeccakGkr.RowsSums.nv_not (KeccakGkr.RowsSums.nv_eq ha hb (by omega) hn)
  show ((SBool.not _).eval E && (SBool.not _).eval E) = false
  rw [h1, h2, ← Bool.decide_and, decide_eq_false_iff_not]
  omega

/-- A product. -/
theorem nv_mulv (ha : a.eval E = BitVec.ofNat 64 m) (hb : b.eval E = BitVec.ofNat 64 n) : (Sym.bin .mul .W64 a b).eval E = BitVec.ofNat 64 (m * n) := by
  show BinOp.apply .mul .W64 (a.eval E) (b.eval E) = _
  rw [ha, hb]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp [Nat.mul_mod]

/-- A product that does not overflow. -/
theorem nv_mulC (ha : a.eval E = BitVec.ofNat 64 m) (hb : b.eval E = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) (h : m * n < 2 ^ 64) : (SBool.cmp .mulC .W64 a b).eval E = false := by
  show CmpOp.apply .mulC .W64 (a.eval E) (b.eval E) = false
  rw [ha, hb]
  have e : ∀ z : BitVec 64, BitVec.unsigned (BitVec.setWidth 64 z) = (z.toNat : Int) := fun z ↦ by rw [BitVec.setWidth_eq]; rfl
  have e2 : (BitVec.setWidth 64 (BitVec.ofNat 64 m) * BitVec.setWidth 64 (BitVec.ofNat 64 n) : BitVec 64) = BitVec.ofNat 64 (m * n) := by rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.ofNat_mul]
  simp only [CmpOp.apply, low, Width.bits]
  rw [bne_eq_false_iff_eq]
  refine (show BitVec.unsigned (_ * _ : BitVec 64) = BitVec.unsigned (BitVec.ofNat 64 (m * n)) from congrArg _ e2).trans ?_
  rw [e, e]
  show ((BitVec.ofNat 64 (m * n)).toNat : Int) = _
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn, Int.natCast_mul]

/-- A difference of 32 bits. -/
theorem nv_sub32 (ha : a.eval E = BitVec.ofNat 64 m) (hb : b.eval E = BitVec.ofNat 64 n) :
    (Sym.bin .sub .W32 a b).eval E = BitVec.ofNat 64 ((m % 2 ^ 32 + 2 ^ 32 - n % 2 ^ 32) % 2 ^ 32) := by
  show BinOp.apply .sub .W32 (a.eval E) (b.eval E) = _
  rw [ha, hb]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem nv_var {j : Nat} {g : Nat → BitVec 64} (h : E.vars = g) (hj : g j = BitVec.ofNat 64 n) : (Sym.var j).eval E = BitVec.ofNat 64 n := by
  show E.vars j = _
  rw [h, hj]

end

end

end ProverX64V3Clmul.Whir.Open.HeapWalk
