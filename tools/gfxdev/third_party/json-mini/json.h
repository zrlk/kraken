/*
 * json-mini: the json-c API subset that libvfio-user 0b28d205 lib/tran.c
 * calls (tran_parse_version_json): json_tokener_parse,
 * json_object_object_get_ex, json_object_get_type, json_object_get_int64,
 * json_object_put. Written for tools/gfxdev; not json-c code.
 */
#ifndef JSON_MINI_H
#define JSON_MINI_H

#include <stdint.h>

typedef int json_bool;

enum json_type {
    json_type_null,
    json_type_boolean,
    json_type_double,
    json_type_int,
    json_type_object,
    json_type_array,
    json_type_string
};

struct json_object;

struct json_object *json_tokener_parse(const char *str);
json_bool json_object_object_get_ex(struct json_object *obj, const char *key,
                                    struct json_object **value);
enum json_type json_object_get_type(const struct json_object *obj);
int64_t json_object_get_int64(const struct json_object *obj);
int json_object_put(struct json_object *obj);

#endif
