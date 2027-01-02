module

public import ProverAsm.Commit.X64.Rows.Whole
public import ProverAsm.Runtime.DispatchRt

/-!
# `rows`: the runtime, the pool and memory since the entry

`Since σ ls bs W m` says what is true at a point of `rows` after code that dispatches, against the entry: the
statement's
`DispatchRt` with no block freed, the mapped memory that stays, the bytes that may differ (`W` besides those that a
dispatch may change), and the new live blocks: `bs`, and the lines of the scratches.

- `Since.step`: across a stretch that may dispatch, and that may free blocks that were not live at the entry.
- `Since.post`: at the return, `RowsPost`; and `RowsPostOff`, if the result is no line of a scratch.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **The runtime, the pool and memory at `m`, since the entry `m0`**, the runtime at `σ`, the scratches with the lines
`ls`. -/
structure Since (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData) (σ : RtState) (ls : Nat → BitVec 64 × Nat) (bs : List (BitVec 64 × Nat)) (W : BitVec 64 → Prop)
    (m : MachineData) : Prop where
  disp : DispatchRt rt σ0 σ pool wp cell T sc [] ls m0 m
  kept : KeptOff (RtMem σ0 T sc.lines m0.dmem) m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem (fun q => DispatchMem S σ0 pool wp T sc m0 q ∨ W q)
  new : NewLiveIn σ0 σ T sc.lines ls bs

variable {rt : Runtime} {S : Nat} {σ0 σ σ' : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {m0 m m' : MachineData} {ls ls' : Nat → BitVec 64 × Nat} {bs bs' : List (BitVec 64 × Nat)}
  {W W' : BitVec 64 → Prop}

/-- What the runtime can change at `m` is what it could change at the entry. -/
theorem Since.rtMem (h : Since rt S σ0 T pool wp cell sc m0 σ ls bs W m) {q : BitVec 64}
    (hq : RtMem σ T ls m.dmem q) : RtMem σ0 T sc.lines m0.dmem q :=
  (rtMem_trans h.disp (fun p hp hm => h.kept p (fun hx => hp (.inl hx)) hm) hq).resolve_right
    fun ⟨_, hr, _⟩ => by cases hr

/-- **What a dispatch at `m` may write is what one at the entry may write.** -/
theorem Since.back (h : Since rt S σ0 T pool wp cell sc m0 σ ls bs W m) (hsp : rspOf m = rspOf m0) {q : BitVec 64}
    (hq : DispatchMem S σ pool wp T { sc with lines := ls } m q) : DispatchMem S σ0 pool wp T sc m0 q := by
  have hrt : ∀ {q}, RtMem σ T ls m.dmem q → DispatchMem S σ0 pool wp T sc m0 q := fun {q} hq => by
    rcases h.rtMem hq with h | h | ⟨i, hi, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr h⟩))))
  have hthr := h.disp.2.2.2.2.2.2.2
  rcases hq with hq | hq | hq | (hq | ⟨hT, hq⟩) | (⟨i, hi, hq | hq⟩ | hq | hq)
  · refine .inl ?_
    unfold scratch at hq ⊢
    rwa [hsp] at hq
  · exact hrt (.inl hq)
  · exact hrt (.inr (.inl hq))
  · rcases h.disp.2.2.2.1 q hq with hq | ⟨i, h0, hi, hin⟩
    · exact .inr (.inr (.inr (.inl (.inl hq))))
    · exact .inr (.inr (.inr (.inl (.inr ⟨by omega, .inl (.inl ⟨i, h0, hi, .inl hin⟩)⟩))))
  · exact .inr (.inr (.inr (.inl (.inr ⟨hT, lateMem_threads hthr hq⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl hq⟩))))
  · exact hrt (.inr (.inr ⟨i, hi, hq⟩))
  · exact hrt (.inl hq)
  · exact hrt (.inr (.inl hq))

/-- **Freed blocks that are the runtime's own at the entry need no mention**: their bytes were the runtime's or unmapped
then, and none was live but for a scratch's line. -/
theorem unfree {freed : List (BitVec 64 × Nat)} (h : DispatchRt rt σ0 σ pool wp cell T sc freed ls m0 m)
    (hb : ∀ q, InRegions freed q → RtMem σ0 T sc.lines m0.dmem q) (hl : ∀ b ∈ freed, b ∉ σ0.live ∨ b ∈ sc.blocks T) :
    DispatchRt rt σ0 σ pool wp cell T sc [] ls m0 m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, fun b hb0 hns _ => h2 b hb0 hns fun hf => (hl b hf).elim (fun h => h hb0) hns, h3, h4,
    fun i hi q hq => .inl ((h5 i hi q hq).elim id (hb q)),
    fun b hb1 hn q hq => .inl ((h6 b hb1 hn q hq).elim id (hb q)),
    fun q hq => ?_, h8⟩
  have hold : RtMem σ0 T sc.lines m0.dmem q → σ0.own q ∨ (m0.dmem.get? q).isNone ∨ InRegions ([] ++ sc.blocks T) q :=
    fun h => h.imp id (Or.imp id fun ⟨i, hi, hx⟩ => ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hx⟩)
  rcases h7 q hq with h | h | ⟨r, hr, hx⟩
  · exact .inl h
  · exact .inr (.inl h)
  · rcases List.mem_append.mp hr with hr | hr
    · exact hold (hb q ⟨r, hr, hx⟩)
    · exact .inr (.inr ⟨r, hr, hx⟩)

/-- **A stretch that may dispatch**, from `m` to `m'`, and that may free the blocks `freed`, live at `m` and not at the
entry. -/
theorem Since.step (h : Since rt S σ0 T pool wp cell sc m0 σ ls bs W m) (hrt : RtAt rt σ0 m0.dmem)
    (hready : PoolReady σ0 T pool wp cell sc m0.dmem) (hsp : rspOf m = rspOf m0) {freed : List (BitVec 64 × Nat)}
    (hd : DispatchRt rt σ σ' pool wp cell T { sc with lines := ls } freed ls' m m')
    (hk : KeptOff (fun q => RtMem σ T ls m.dmem q ∨ InRegions freed q) m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (fun q => DispatchMem S σ pool wp T { sc with lines := ls } m q ∨
      InRegions freed q ∨ W' q))
    (hb : ∀ q, InRegions freed q → RtMem σ0 T sc.lines m0.dmem q) (hl : ∀ b ∈ freed, b ∉ σ0.live ∨ b ∈ sc.blocks T)
    (hn : NewLiveIn σ0 σ' T sc.lines ls' bs') :
    Since rt S σ0 T pool wp cell sc m0 σ' ls' bs' (fun q => W q ∨ W' q) m' := by
  have hrtD : ∀ {q}, RtMem σ0 T sc.lines m0.dmem q → DispatchMem S σ0 pool wp T sc m0 q := fun {q} hq => by
    rcases hq with h | h | ⟨i, hi, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr h⟩))))
  refine ⟨unfree (h.disp.trans hd (fun p hp hm => h.kept p (fun hx => hp (.inl hx)) hm) hrt hready
      fun b hb => by cases hb) hb hl, fun p hp hm => ?_, fun q hq => ?_, hn⟩
  · refine hk p (fun hx => hp (hx.elim h.rtMem (hb p))) (h.kept p hp hm)
  · refine (hs q fun hx => hq ?_).trans (h.same q fun hx => hq (hx.imp id .inl))
    rcases hx with hx | hx | hx
    · exact .inl (h.back hsp hx)
    · exact .inl (hrtD (hb q hx))
    · exact .inr (.inr hx)

/-- **At the return**: the result is the vector at `out`, the one new block that is no line of a scratch. -/
theorem Since.post {N start n : Nat} {lane : Nat → Array K} {ps : List Nat} {out : BitVec 64}
    (h : Since rt S σ0 T pool wp cell sc m0 σ ls [(out, 8 * (n * ps.length))] W m)
    (hW : ∀ q, W q → InRange (reg m0 .rdi) 24 q ∨ InRange out (8 * (n * ps.length)) q)
    (hregs : ∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r) (hdf : m.df = false)
    (hsz : 8 * (n * ps.length) < 2 ^ 63) (h0 : out ≠ 0) (h8 : out.toNat % 8 = 0)
    (hlive : (out, 8 * (n * ps.length)) ∈ σ.live) (hnew : (out, 8 * (n * ps.length)) ∉ σ0.live ∨
      ∃ i < T, (out, 8 * (n * ps.length)) = lineBlock (sc.lines i))
    (hbytes : ∀ i < 8 * (n * ps.length), RtMem σ0 T sc.lines m0.dmem (out + BitVec.ofNat 64 i) ∧
      ¬scratchRet m0 S (out + BitVec.ofNat 64 i))
    (hrows : KsAt m.dmem out (rowsOut N start n lane ps)) (w0 : UsizeAt m.dmem (reg m0 .rdi) (n * ps.length))
    (w8 : UsizeAt m.dmem (off (reg m0 .rdi) 8) out.toNat)
    (w16 : UsizeAt m.dmem (off (reg m0 .rdi) 16) (n * ps.length)) :
    RowsPost rt S σ0 T pool wp cell sc N start n lane ps m0 m ∧
      ((∀ i < T, (out, 8 * (n * ps.length)) ≠ lineBlock (ls i)) → RowsPostOff rt S σ0 T pool wp cell sc N start n lane ps m0 m) := by
  suffices hp : DispatchPostAt rt S σ0 σ pool wp cell T sc (fun p ↦ InRange (reg m0 .rdi) 24 p ∨ InRange out (8 * (n * ps.length)) p) m0.dmem ls m0 m ∧
      VecKAt m.dmem (reg m0 .rdi) out (rowsOut N start n lane ps) ∧ UsizeAt m.dmem (reg m0 .rdi) (n * ps.length) ∧
      FreshD S σ0 σ T sc.lines m0 m out (8 * (n * ps.length)) from
    ⟨⟨σ, out, n * ps.length, ⟨ls, hp.1⟩, hp.2.1, hp.2.2.1, hp.2.2.2⟩, fun hl => ⟨σ, ls, out, n * ps.length, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hl⟩⟩
  have hlen : (rowsOut N start n lane ps).length = n * ps.length := length_rowsOut ps
  have hla := h.disp.1.2.1
  refine ⟨⟨h.disp, ⟨hregs, h.kept⟩, hdf, fun q hq => ?_⟩,
    ⟨⟨n * ps.length, w0, w8, ?_, ?_, by omega, h0, h8⟩, hrows⟩, w0,
    ⟨⟨(hla.2.2 _ hlive).1, (hla.2.2 _ hlive).2.1, fun i hi => ⟨.inr (.inr (hbytes i hi).1), hla.1 _ hlive i hi,
      (hbytes i hi).2⟩⟩, hlive, hnew⟩⟩
  · by_cases hin : InRange out (8 * (n * ps.length)) q
    · exact absurd (.inr (.inr hin)) hq
    refine h.same q fun hx => hq ?_
    rcases hx with hx | hx
    · refine .inl ⟨hx, fun ⟨b, hb, h1, h2, h3⟩ => ?_⟩
      rcases h.new b hb h1 with hb | ⟨i, hi, he⟩
      · rw [List.mem_singleton.mp hb] at h3
        exact hin h3
      · exact h2 i hi he
    · exact .inr (hW q hx)
  · show UsizeAt _ _ (rowsOut N start n lane ps).length
    rw [hlen]; exact w16
  · show (rowsOut N start n lane ps).length ≤ _
    rw [hlen]

end

end

end ProverAsm.Commit.X64.Rows
