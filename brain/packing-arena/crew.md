# crew: the cloud lanes

Five reusable OpenHands Cloud agent profiles, named `theorums-packing-1` … `theorums-packing-5`.
A profile is the lane's identity; a conversation is one shift. **Reuse the profile — never create a
new one per task.** Creating profiles is the failure mode: it burns the 10-agent budget and loses the
lane's lineage.

## How to launch a shift (the recipe that works)

```sh
# create a lane once (201 Created). The body is flat; a nested {"openhands": {...}} is rejected.
curl -sS -X POST -H "Authorization: Bearer $OPENHANDS_API_KEY" -H "Content-Type: application/json" \
  -d '{"agent_kind":"openhands","llm_profile_ref":"Default"}' \
  "https://app.all-hands.dev/api/agent-profiles/theorums-packing-6?scope=personal"

# start a shift: the profile id is what makes it the same agent
curl -sS -X POST -H "Authorization: Bearer $OPENHANDS_API_KEY" -H "Content-Type: application/json" \
  -d '{"agent_profile_id":"<profile-uuid>","selected_repository":"CreadevOrg/theorums",
       "selected_branch":"staging","title":"<lane>: <task>",
       "initial_message":{"content":[{"type":"text","text":"<self-contained brief>"}]}}' \
  https://app.all-hands.dev/api/v1/app-conversations
```

`POST /api/v1/app-conversations` is asynchronous: it returns a **start-task**, and the
`app_conversation_id` appears only when the task is `READY`. Poll it with repeated query params —
`?ids=a&ids=b`, not `ids=a,b`, which 422s:

```sh
curl -sS -H "Authorization: Bearer $OPENHANDS_API_KEY" \
  "https://app.all-hands.dev/api/v1/app-conversations/start-tasks?ids=<task>&ids=<task>"
```

Then `GET /api/v1/app-conversations?ids=<conv>&ids=<conv>` for `execution_status`, `sandbox_status`
and `conversation_ui_url`. The UI link is `<base>/canvas/conversations/<id>`; never share this
record's `conversation_url`, which is the sandbox agent-server API.

## The lanes and their standing briefs

| lane | profile id | standing brief |
|---|---|---|
| theorums-packing-1 | 5aea2a49-d1a8-4f16-b14d-d614f6d4b89e | Lean environment bring-up: elan, `leanprover/lean4:v4.37.1`, the pinned PackingArena-Verify lake project, compile `library/sweep.lean`, then `cirincir/1` |
| theorums-packing-2 | 22ca495f-664c-4ec6-98db-29d6afe88970 | the rest of the `cirin*/1` batch: `cirincross/1`, `cirinl/1`, `cirint/1`, `cirinhep/1` |
| theorums-packing-3 | d2a52e1d-3f77-4f82-a365-59bfe03fbd83 | `cirinpen/2`: `pent_width`, `pent_diameter`, the arrangement, the closing algebra |
| theorums-packing-4 | 08861a49-a7cb-49ac-beed-3c3e0f3dfb42 | certify and submit adapters for the new threads, mirroring `cirinhex/2` |
| theorums-packing-5 | 6bc2e2e8-2b1e-4558-b9ea-9dbb43bd9df3 | the area-tight tier: case list, three tiling rules, the shared area lemma sketch |

## Shifts in flight (2026-12-23)

| lane | app_conversation_id | state |
|---|---|---|
| theorums-packing-1 | 4db2690a60064d3583fd35ef0f24db29 | running |
| theorums-packing-2 | 79af3735c9094da5943af50911597b0c | running |
| theorums-packing-3 | 61683d180c9a42d4a330bc66aa209f1c | running |
| theorums-packing-4 | cc66dac61ae44b6c89acf025079e4744 | running |
| theorums-packing-5 | 019fbc2359604e6e84f3e1df1a4149b3 | running |

Billing and concurrency: prefer five running at once; a lane's shift can be stopped and its profile
reused the next day. Nothing here creates a new agent, so the count stays at five.
