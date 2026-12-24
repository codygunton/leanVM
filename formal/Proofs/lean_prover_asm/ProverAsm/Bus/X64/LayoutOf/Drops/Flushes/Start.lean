module

public import ProverAsm.Bus.X64.LayoutOf.Drops.Flushes.Facts
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Drops.Flushes.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFlushesFlushes

/-!
# `drop_glue::<Flushes>`: the start

From the entry the pushes reach `st` (`entry_step`). At `st` (`st_step`): `push`'s row `0`, or with no
row `push`'s buffer's `free` (`pb`) or, with none, `q`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Drops.Flushes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (c_zero envAt_vars gOf_some gOf_cut)
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutFlushesFlushes

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wSt := run code (jumpTable code) cuts st.i st.S

/-- A value below `2^64` is `0` as a word exactly when it is `0`. -/
theorem ofNat_eq0 {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = 0 ↔ n = 0 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem ptr_eval (p : BitVec 64) : BitVec.ofNat 64 p.toNat = p := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f : FlushesRs} {s : FlushesShape}
  {m0 : MachineData}

/-- A side's three header words, at `24 · sd` of the `Flushes`. -/
theorem side_words (h : DropFlushesPre rt S σ0 f s m0) {sd : Nat} (hsd : sd < 2) :
    UsizeAt m0.dmem (off (reg m0 .rdi) (24 * sd)) (side s sd).buf.cap ∧
      UsizeAt m0.dmem (off (reg m0 .rdi) (24 * sd + 8)) (side s sd).buf.ptr.toNat ∧
      UsizeAt m0.dmem (off (reg m0 .rdi) (24 * sd + 16)) (rows f sd).length := by
  obtain ⟨h0, h8, h16, -⟩ := (side_at h hsd).1
  rw [off_off'] at h8 h16
  exact ⟨h0, h8, h16⟩

/-- **The entry**: the pushes, to `st`, every block live. -/
theorem entry_step (hp : Placed code k) (h : DropFlushesPre rt S σ0 f s m0) (hS : 64 ≤ S) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k m0 S σ0 s st (PSt rt σ0 m0 s) g' st')
      ⟨m0, Host.addrOf k⟩ := by
  have hin := pre_in h
  have hA := entry_at (k := k) hin hS
  have hc : Std 64 entry = true := by decide
  have h17 := (base0 hA hc).1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, next_df hA hm hpc (B := st) (σ := []) (p := 2)
    (lim := [(0, 0, 64)]) (by decide +kernel) rfl (by decide +kernel) ?_ (fun q hq => by cases hq)
    (mem_leaf hin hS hA hc hm (lim := [(0, 0, 64)]) (by decide +kernel) (by decide) hA.p)⟩, trivial⟩
  refine fresh_drop hin hS (hA.kept.trans (hm.kept_ro hA.wf))
    (by rw [Cut.regions_get]; simp [st, mk, gOf_cut (j := 17) (σ := []) rfl, h17])
    (fun r hr hro => by simp [st, mk] at hr hro; omega) fun r hr b n hb => ?_
  have hr2 : r = 2 := by have := regions_lt (B := st.toCut) hb; simp [st, mk] at this; omega
  subst hr2
  rw [Cut.regions_get] at hb
  simp only [st, mk, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨by decide, by decide, .inl ⟨by decide, ?_⟩⟩
  rw [gOf_cut (σ := []) rfl, show g0 64 m0 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  exact ⟨_, List.mem_singleton_self _, 0, by omega, by simp⟩


omit [Host] in
/-- `side s sd`'s buffer's block is one of the `Flushes`' blocks. -/
theorem side_buf_sub (s : FlushesShape) {sd : Nat} (hsd : sd < 2) : (side s sd).buf.block 24 ⊆ s.blocks :=
  fun _ hb => side_blocks_sub s hsd (List.mem_append_left _ hb)

/-- **To a row loop's head** at the row `i`, the rows before it freed. -/
theorem to_hd (h : DropFlushesPre rt S σ0 f s m0) (hS : 64 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {x st' : MachineState}
    (hA : AtF k m0 S σ0 s A P g x) (hA0 : Std 64 A = true) {Sy : SState}
    (hm : Match (A.envAt k g x.data) Sy st'.data) {sd : Nat} (hsd : sd < 2)
    (hpc : st'.pc = Host.addrOf (k + (hd sd).i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A (hd sd) 3 Sy lim = true) (hcov : (A.dirty ++ lim).all (covered σ [] A (hd sd)) = true)
    (hw : writesWithin Sy lim = true) (hl : LimF 64 lim = true) (h17 : σ.lookup 17 = none) {i : Nat}
    (hrow : Row f s sd i (gOf σ (A.envAt k g x.data))) (hM : Mem rt σ0 m0 s.blocks (liveRow s sd i) x.data) :
    AtF k m0 S σ0 s (hd sd) (PHd rt σ0 m0 f s sd) (gOf σ (A.envAt k g x.data)) st' := by
  have hin := pre_in h
  refine next_df hA hm hpc hok rfl hcov ?_ (fun q hq => by cases hq) ⟨i, hrow, mem_leaf hin hS hA hA0 hm hw hl hM⟩
  refine fresh_drop hin hS (hA.kept.trans (hm.kept_ro hA.wf))
    (by rw [Cut.regions_get]; simp [hd, mk, gOf_cut (j := 17) h17, (base0 hA hA0).1])
    (fun r hr hro => by simp [hd, mk] at hr hro; omega) fun r hr b n hb => ?_
  have hr3 : r = 3 := by have := regions_lt (B := (hd sd).toCut) hb; simp [hd, mk] at this; omega
  subst hr3
  rw [Cut.regions_get] at hb
  simp only [hd, mk, ↓reduceIte, List.cons_append, List.nil_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨by simp [hd, mk], by decide, .inr ⟨by simp [hd, mk], ?_⟩⟩
  rw [hrow.2.1]
  exact row_inside h hsd hrow.1 (side_buf_sub s hsd)

/-- **At `st`**: `push`'s row `0`, or its buffer's `free`, or `q`. -/
theorem st_step (hp : Placed code k) (h : DropFlushesPre rt S σ0 f s m0) (hS : 64 ≤ S) {g : Nat → BitVec 64}
    {x : MachineState} (hA : AtF k m0 S σ0 s st (PSt rt σ0 m0 s) g x) : Next k rt S σ0 f s m0 0 g x := by
  have hin := pre_in h
  have hc : Std 64 st = true := by decide
  have hM : Mem rt σ0 m0 s.blocks s.blocks x.data := hA.p
  obtain ⟨wc, wp, wl⟩ := side_words h (sd := 0) (by decide)
  have lc : (st.envAt k g x.data).load 2 0 8 = BitVec.ofNat 64 (side s 0).buf.cap :=
    load_hdr h hS hA hc rfl hM (by decide) wc
  have lp : (st.envAt k g x.data).load 2 8 8 = BitVec.ofNat 64 (side s 0).buf.ptr.toNat :=
    load_hdr h hS hA hc rfl hM (by decide) wp
  have ll : (st.envAt k g x.data).load 2 16 8 = BitVec.ofNat 64 (rows f 0).length :=
    load_hdr h hS hA hc rfl hM (by decide) wl
  have hrl := rows_len h (sd := 0) (by decide)
  have hlen0 : (rows f 0).length = 0 → s.blocks = s.push.buf.block 24 ++ s.pull.blocks := fun h0 => by
    have hr0 : (side s 0).rows.length = 0 := by rw [hrl, h0]
    have : s.push.rows = [] := List.eq_nil_of_length_eq_zero hr0
    simp [FlushesShape.blocks, FormssShape.blocks, this]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wSt ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  all_goals simp only [CondsOk, AllOf, DropForms.c_eq0, and_true, Sym.eval, DyingNext.and_self, lc, ll,
    ofNat_eq0 wc.1, ofNat_eq0 wl.1, decide_eq_true_eq, decide_eq_false_iff_not] at hcd
  · -- no row, no buffer: `q`
    obtain ⟨hc0, hl0⟩ := hcd
    have hb : s.push.buf.block 24 = [] := by simp [Buf.block, show s.push.buf.cap = 0 from hc0]
    refine .done _ (.inr ⟨5, _, next_df hA hm hpc (B := q) (σ := []) (p := 3) (lim := [])
      (by decide +kernel) rfl (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
      (P' := PQ rt σ0 m0 s) ?_, ?_⟩)
    · exact (mem_leaf hin hS hA hc hm (lim := []) (by decide +kernel) (by decide) hM).perm
        (by rw [hlen0 hl0, hb, List.nil_append])
    · show blk < 3 * blk
      have := blk_eq; omega
  · -- no row, a buffer: its `free`
    obtain ⟨hc0, hl0⟩ := hcd
    refine .done _ (.inr ⟨4, _, next_df hA hm hpc (B := pb) (σ := [(21, .load 2 8 8)]) (p := 3) (lim := [])
      (by decide +kernel) rfl (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
      ⟨by rw [gOf_some rfl]; simp only [Sym.eval, lp, ptr_eval]; rfl, hc0, ?_⟩, ?_⟩)
    · exact (mem_leaf hin hS hA hc hm (lim := []) (by decide +kernel) (by decide) hM).perm
        (by rw [hlen0 hl0])
    · show blk + 1 < 3 * blk
      have := blk_eq; omega
  · -- `push`'s row `0`
    have hpos : 0 < (rows f 0).length := Nat.pos_of_ne_zero hcd
    let σ : List (Nat × Sym) := [(19, .load 2 8 8), (20, .load 2 16 8), (21, .load 2 8 8)]
    have e19 : gOf σ (st.envAt k g x.data) 19 = (side s 0).buf.ptr := by
      rw [gOf_some rfl]; simp only [Sym.eval, lp, ptr_eval]
    have e20 : gOf σ (st.envAt k g x.data) 20 = BitVec.ofNat 64 ((rows f 0).length - 0) := by
      rw [gOf_some rfl]; simp only [Sym.eval, ll, Nat.sub_zero]
    refine .done _ (.inr ⟨1, _, to_hd h hS hA hc hm (sd := 0) (by decide) hpc (σ := σ) (lim := [])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) rfl (i := 0)
      ⟨hpos, by rw [e19, Nat.mul_zero, off_zero], e20, by rw [gOf_some rfl]; simp only [Sym.eval, lp, ptr_eval]⟩
      (hM.perm (live_zero s 0).symm), ?_⟩)
    show (2 - 0) * blk + 3 * (gOf σ (st.envAt k g x.data) 20).toNat + (2 - 0) < 3 * blk
    have := row_lt (gOf σ (st.envAt k g x.data) 20) (c := 2) le_rfl
    omega

end

end

end ProverAsm.Bus.X64.LayoutOf.Drops.Flushes
